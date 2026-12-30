module

public import TlsAuthentication.Foundations.GenFullIndexCore
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Foundations.Causal
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Targets.Game
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# Running the adaptive client up to its first post-setup entropy request

Give the initial time to each call and inspect the resulting host program.
Follow completed pure calls with their exact results. On a live capture
the only remaining possible host operation in a call is a random-byte read.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn Recorder

variable {addr : Vector UInt8 4} {s mid : Spec.TlsConn.State} {reply : Result} {q : Command}
  {host : Spec.Host} {i now : Nat}

@[expose] public def afterClock {α : Type} (now : Nat) : Spec.HostComp α → Spec.HostComp α
  | .call .clock k => k (now * 10^9)
  | p => p

@[expose] public def firstCall (addr : Vector UInt8 4) (now : Nat) :
    Plan Call Result World → Nat → Spec.TlsConn.State → Nat
  | .stop _, _, _ => 0
  | .ask call next, k, st =>
    match afterClock now (Spec.TlsConn.step addr st call).run with
    | .pure (.done (mid,r)) => firstCall addr now (next r) (k+1) mid
    | _ => k+1

private theorem afterClock_step (addr : Vector UInt8 4) (s : Spec.TlsConn.State) (call : Call)
    (host : Spec.Answers) (clock : host .clock 0 / 10^9 = now) :
    (afterClock now (Spec.TlsConn.step addr s call).run).runFrom host beginCounts =
      (Spec.TlsConn.step addr s call).run.runFrom host (fun _ => 0) := by
  rw [ReplayHost.after_time,clock]
  change (ReplayHost.rest addr s call (now * 10^9 / 10^9)).run.runFrom _ _ = _
  rw [Nat.mul_div_cancel _ (by decide : 0 < 10^9)]

private theorem same_count_pure {α : Type} {p : Spec.HostComp α} {a : Spec.Answers}
    {n m : Count} {y : α} (hit : p.runFrom a n = (y,m))
    (same : ∀ op, m op = n op) : p = .pure y := by
  cases p with
  | pure x =>
    have eq : x = y := (Prod.mk.inj hit).1
    rw [eq]
  | call op next =>
    have step := ReplayHost.monotone (next (a op (n op))) a
      (fun j => if j = op then n op + 1 else n j) op
    rw [Spec.HostComp.runFrom] at hit
    rw [hit] at step
    simp only [↓reduceIte,same] at step
    omega

public theorem passive_counts (addr : Vector UInt8 4) (s : Spec.TlsConn.State) (q : Command)
    (a : Spec.Answers) (passive : q.call ≠ .connect) :
    ((Spec.TlsConn.step addr s q.call).run.runFrom a (fun _ => 0)).2 = beginCounts := by
  cases q with
  | connect => exact (passive rfl).elim
  | getError _ => rfl
  | feed _ => rfl
  | drain n =>
    cases n with
    | zero => rfl
    | succ n =>
      rcases s with ⟨cfg, rng, stage, ⟨input, exhausted, output⟩, records, received, alerts, status, events⟩
      cases output <;> rfl

public theorem firstCall_step (next : Result → Plan Call Result World)
    (clock : host (i+1) .clock 0 / 10^9 = now)
    (prev : Possible Total (core s)) (live : mid.stage ≠ .failed)
    (original : stepAt (spec addr) host i s q.call = .done (mid,reply)) :
    firstCall addr now (.ask q.call next) i s =
      if ((Spec.TlsConn.step addr s q.call).run.runFrom (host (i+1)) (fun _ => 0)).2
        .randomByte = 0 then firstCall addr now (next reply) (i+1) mid else i+1 := by
  let a := host (i+1)
  let m := ((Spec.TlsConn.step addr s q.call).run.runFrom a (fun _ => 0)).2
  have time : m .clock = beginCounts .clock := by
    by_cases conn : q.call = .connect
    · have live0 := previous_alive (addr := addr) (host := host) (i := i) (s := s) q original live
      unfold m
      rw [conn] at original ⊢
      exact spent_clock prev live0 live original
    exact congrFun (passive_counts addr s q a conn) .clock
  have hit : (afterClock now (Spec.TlsConn.step addr s q.call).run).runFrom a beginCounts =
      (.done (mid,reply),m) := (afterClock_step addr s q.call a clock).trans (Prod.ext original rfl)
  erw [firstCall.eq_def addr now (.ask q.call next) i s]
  dsimp only
  by_cases zero : m .randomByte = 0
  · have pure := same_count_pure hit (by rintro (_|_); exact zero; exact time)
    rw [ite_eq_left zero,pure]
  rw [ite_eq_right zero]
  split
  · rename_i _ _ pure
    rw [pure,Spec.HostComp.runFrom] at hit
    exact (zero (congrFun (Prod.mk.inj hit).2.symm .randomByte)).elim
  · rfl

end TlsAuthentication.Foundations.Generator.Machine
