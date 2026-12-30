module

public import TlsAuthentication.Foundations.GenExecTransfer
public import TlsAuthentication.Foundations.GenExecQuiet
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Targets.Environment
import all TlsAuthentication.Targets.Client
import all Spec
import all tls.Random
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-! # A sufficient local check for transporting a fresh retry

No host query is forbidden by the deployment assumptions. This result
charges the initial-only readout on paths where the local check fails.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
variable {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
  {ys : List Reply} {cfg : Config} {c : Oracle.Instruction} {ε : Rat} {P : Ω → Prop}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

@[expose] public def LocalDraws (d : Deployment Ω S) (u : Ω) (rs : List Reply) : Prop :=
  ∃ g, (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩ (d.publicInput u).cfg).run.run
    (d.host u 0) = .done g ∧ Quiet ⟨d.address,(d.publicInput u).epoch⟩ g rs

public theorem ready (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (off : Offered d q a u xs)
    (localRun : LocalDraws d u (xs ++ ys)) : TwoBlocks d en a u xs ys := by
  intro v hv aligned
  obtain ⟨g,init,quiet⟩ := localRun
  obtain ⟨_,view,last,t,b,w,done,cap,pref,demand⟩ := off
  have profile : d.publicInput u = d.publicInput v := by
    have eq := congrArg (fun x => (en.generate x).1) aligned.1
    rwa [env.registry.sampled u hu,env.registry.sampled v hv] at eq
  have left : d.host u 0 .clock 0 / 10^9 = (d.publicInput u).epoch := env.clock u hu 0 0
  have right : d.host v 0 .clock 0 / 10^9 = (d.publicInput v).epoch := env.clock v hv 0 0
  have time : d.host u 0 .clock 0 / 10^9 = d.host v 0 .clock 0 / 10^9 := by
    rw [left,right,profile]
  obtain ⟨_,_,⟨s,start,_⟩,_⟩ := cap
  change (Spec.TlsConn.setup d.address (d.publicInput u).cfg).run.run (d.host u 0) = .done s at start
  have actual := setup_rng start
  rw [left,init] at actual
  obtain rfl := Spec.Partial.done.inj actual
  obtain ⟨copy,_⟩ := ReplayHost.start_congr (b := d.host v) (plan := (d.game.sample a u).schedule.plan [])
    (cfg := (d.publicInput u).cfg) (env.capacity a u hu) start aligned.2.2.1 time
  have setup := setup_rng copy
  rw [right,profile] at setup
  rw [profile] at quiet
  obtain ⟨final,run⟩ := quiet_served (d := d) (v := v) (xs := xs) (ys := ys)
    (Nat.le_trans (by decide) env.cost.depth) quiet
  exact ⟨_,final,setup,run⟩

end TlsAuthentication.Foundations.Generator.Machine
