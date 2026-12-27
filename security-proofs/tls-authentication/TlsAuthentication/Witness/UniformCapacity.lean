module

public import TlsAuthentication.Witness.UniformCapacityCall
import all TlsAuthentication.Witness.UniformCapacityCall
import all TlsAuthentication.Witness.UniformCapacityEffect
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.UniformCapacityFrames
import all TlsAuthentication.Witness.UniformCapacityProgram
import all TlsAuthentication.Witness.SetupMeter
import all TlsAuthentication.Witness.HostUse
import all TlsAuthentication.Witness.Grid
import all TlsAuthentication.Witness.ClientRun
import all tls.Connection
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Input
import all tls.Alerts
import all tls.Wire
import all tls.Random
import all Spec
import all HostComp
import all Partial
import all Init.Data.Range.Basic
import Init.Data.Range.Lemmas

/-! # Reducing every adaptive connect to a protocol-only draw condition -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

open Experiment
open Handshake (address)
attribute [local irreducible] law key credential secret profile gridHost handshake Rng.draw
  Spec.TlsConn.setup Handshake.openClient

private theorem command (s : Client) (cmd : Command) (h : Ready s) :
    Silent (Spec.TlsConn.execute cmd.call) s (fun _ t => Ready t) := by
  cases cmd with
  | connect => exact execute_connect _ h
  | feed bs =>
    let out := {s with
      transport.input := s.transport.input ++ bs
      transport.inputExhausted := s.transport.inputExhausted && bs.isEmpty}
    exact Silent.done (a := Result.ret bs.length) (t := out) rfl h
  | getError ret =>
    exact Silent.done (a := Result.ret (errorCode s ret)) (t := s) rfl h
  | drain n =>
    rw [Command.call,Spec.TlsConn.execute,bioRead]
    split
    · exact Silent.pure h
    apply Silent.get
    dsimp only
    split
    · exact Silent.pure h
    let bs := s.transport.output.take n
    exact Silent.done (a := Result.retBytes bs.length bs)
      (t := {s with transport.output := s.transport.output.drop n}) rfl h

private theorem cost (s : Client) (cmd : Command) (stream : Bytes) (part : Nat)
    (h : Ready s) :
    let run := ((spec address).step s cmd.call).run.runFrom
      (gridHost epoch stream part) (fun _ => 0)
    run.2 .randomByte = 0 ∧ ∀ t reply, run.1 = .done (t,reply) → Ready t := by
  obtain ⟨z,run,ok⟩ := command s cmd h
  let ans := gridHost epoch stream part
  let cnt : Spec.HostOp → Nat := fun op => if op = .clock then (0 : Nat) + 1 else 0
  have now : HostComp.now.runFrom ans (fun _ => 0) = (epoch,cnt) := by
    change (gridHost epoch stream part .clock 0 / 10^9,cnt) = _
    rw [grid_clock]
  let f : Nat → PartialComp (Client × Result) := fun time => do
    let (x,i) ← ((Spec.TlsConn.execute cmd.call).run ⟨address,time⟩).run s
    return (i,x)
  have unroll : ((spec address).step s cmd.call).run.runFrom ans (fun _ => 0) =
      (f epoch).run.runFrom ans cnt := by
    exact HostUse.bind_done _ (HostUse.lift_done now)
  have value : ((Spec.TlsConn.execute cmd.call) ⟨address,epoch⟩).run s = HostComp.pure z := run
  dsimp only
  rw [unroll]
  dsimp only [f,ReaderT.run]
  rw [value]
  cases z with
  | loops => exact ⟨rfl,by intro t reply eq; cases eq⟩
  | done pair =>
    obtain ⟨r,t⟩ := pair
    refine ⟨rfl,?_⟩
    intro u a eq
    change Spec.Partial.done (t,r) = .done (u,a) at eq
    cases eq
    exact ok r t rfl

private theorem schedule (stream : Bytes) (l : Limits) (p : Schedule) (past : List ServerSend)
    (k : Nat) (s : (spec address).State) (h : Ready s) :
    HostUse.connects (spec address) (gridHost epoch stream) l (p.plan past) k s := by
  induction p generalizing s k past with
  | stop => rw [Schedule.plan, HostUse.connects]; trivial
  | issue sent cmd next ih =>
    rw [Schedule.plan, HostUse.connects]
    have run := cost s cmd stream (k+1) h
    dsimp only at run ⊢
    rw [run.1]
    refine ⟨fun _ => Nat.zero_le _,?_⟩
    split
    · trivial
    · rename_i t r eq
      split
      · rw [HostUse.connects]; trivial
      · exact ih r _ _ _ (run.2 t r eq)

/-- A protocol-tree premise, over random-generator transitions and
incoming messages only. No call schedule, API steps, or host bounds occur. -/
@[expose] public def Checked (issue : Issuer) : Prop :=
  ∀ ω, law.support ω → ∀ g₀ : Rng,
    Handshake.openClient issue ω = (.done {cfg := (profile issue ω.1.1).cfg,rng := g₀},48) →
    Safe (handshake (profile issue ω.1.1).cfg) g₀

/-- The local draw property implies the original per-part bound for every
adaptive network program, including interrupted and looping executions. -/
public theorem connect_calls {issue : Issuer} (plain : Plain issue) (safe : Checked issue)
    (r : Responder) : HostUse.connectCalls (deployment issue r) := by
  intro a ω hw
  obtain ⟨_,_,_,g,_,_,_,init,_⟩ := UniformRng.draws issue plain ω
  let p := ((deployment issue r).game.sample a ω).schedule
  let cfg := (profile issue ω.1.1).cfg
  let s : Client := {cfg,rng := g}
  have ready : Ready s := safe ω hw g init
  let x := ((deployment issue r).game.sample a ω).input
  have start : (((spec (deployment issue r).address).setup x.config).run.runFrom
      (x.host 0) (fun _ => 0)).1 = .done s := by
    unfold Handshake.openClient Handshake.counted at init
    exact (Prod.mk.inj init).1
  dsimp only
  rw [start]
  exact schedule ω.2 _ p [] 0 s ready

end TlsAuthentication.Witness.Site.Capacity
