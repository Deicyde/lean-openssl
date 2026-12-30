module

public import TlsAuthentication.Foundations.SignObsExecute
import all TlsAuthentication.Foundations.AuthGeneralUniform
import all TlsAuthentication.Foundations.AuthGeneralTransfer
import all TlsAuthentication.Foundations.ReplayLog
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Targets.Environment
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# Replaying the complete recorded log on the canonical grid

The original budget certifies agreement through setup and all live calls.
Use the driver invariant to obtain the draw replay obligations for the
replacement host. The replay agreement theorem then identifies the
resulting trace with the original, including its action replies.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Composition Experiment Targets.Recorder Spec.TlsConn

private theorem transfer_logged {addr : Vector UInt8 4} {sample : Sample}
    {host : Spec.Host} {l : Limits} {x : Observation}
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (time : ∀ k, sample.host k .clock 0 / 10^9 = host k .clock 0 / 10^9)
    (grid : ∀ k, k < l.rounds + 1 → ∀ j, j < l.bytesPerPart →
      sample.host k .randomByte j = host k .randomByte j)
    (budget : usesBudget (spec addr) sample.input l)
    (done : execute (spec addr) sample.input = .done x)
    (cap : Captured (instrument actual) addr sample x last t b w) :
    ∃ st : Spec.TlsConn.State, (setup addr sample.config).run.run (host 0) = .done st ∧
      Logged (instrument actual) addr host 0 st x.log last t := by
  obtain ⟨_,connected,⟨st,init,record⟩,_⟩ := cap
  obtain ⟨setup',remaining⟩ := ReplayHost.start_congr (b := host)
    (plan := sample.schedule.plan []) budget init (grid 0 (Nat.succ_pos _)) (time 0)
  have path : Branch (sample.schedule.plan []) x.log x.world := (execute_iff.mp done).1
  have cmds := Bridge.schedule_calls (p := sample.schedule) (past := []) path
  have live : last.stage ≠ .failed := by rw [connected]; intro h; cases h
  obtain ⟨rng,rfl⟩ := started (x := sample) init
  have start := init_total sample.config rng
  have prior : Possible Total (core {cfg := sample.config,rng}) := ⟨_,_,_,_,start⟩
  obtain ⟨plays,_⟩ := scan_ok time grid path remaining cmds prior live record
  obtain ⟨_,_,_,log,_⟩ := (actual_advances addr sample.config).plays
    (s := {cfg := sample.config,rng}) (pairs := x.log) start plays cmds live
  have same := (replay_log time grid path path remaining cmds prior live record log).2.2.2
  exact ⟨_,setup',same.symm ▸ log⟩

variable {Ω S : Type} {plan : ServicePlan S} {d : Deployment Ω S} {a : d.Attacker}
  {z : Advice d} {en : Enrollment Ω} {q : Resources} {ω : Ω} {x : Observation}

public theorem canonical_logged (env : Conditional.Environment d plan en q)
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w) :
    ∃ st : Spec.TlsConn.State,
      (setup d.address (d.publicInput ω).cfg).run.run ((canonical d a z ω).host 0) = .done st ∧
      Logged (instrument actual) d.address (canonical d a z ω).host 0 st x.log last t := by
  subst z
  exact transfer_logged (sample := d.game.sample a ω) (l := d.limits)
    (fun k => (env.clock ω hw k 0).trans
      (Authority.Stream.clock_second d.limits (d.publicInput ω).epoch k (hostGrid d ω)).symm)
    (fun k hk j hj =>
      (Authority.Stream.grid_byte d.limits (d.publicInput ω).epoch k j (hostGrid d ω) hk hj).symm)
    (env.capacity a ω hw) done cap

end TlsAuthentication.Foundations.Signatures.Order.Observed
