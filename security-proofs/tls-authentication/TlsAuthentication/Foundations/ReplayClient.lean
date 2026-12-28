module

public import TlsAuthentication.Foundations.ReplayLog
public import TlsAuthentication.Foundations.ReplayStart
public import TlsAuthentication.Foundations.ReplayInput
public import TlsAuthentication.Foundations.ReplayServer
public import TlsAuthentication.Foundations.BodyReplay
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.AnnotateLimit
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# The captured flight is determined by the CA input and bounded advice

The two executions can use different underlying samples. The hypotheses
identify no hidden service state, host answers outside the grid, or
subsecond clock values. The conclusion includes the entire observation.
-/

namespace TlsAuthentication
open Spec.TlsConn Targets Composition Experiment

namespace Targets.Recorder

public theorem replay_capture {addr : Vector UInt8 4} {l : Limits} {x y : Sample}
    {v v' : Observation} {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}
    (cfg : x.config = y.config) (plan : x.schedule = y.schedule)
    (time : ∀ k, x.host k .clock 0 / 10^9 = y.host k .clock 0 / 10^9)
    (grid : ∀ k, k < l.rounds + 1 → ∀ j, j < l.bytesPerPart →
      x.host k .randomByte j = y.host k .randomByte j)
    (limit : usesBudget (spec addr) x.input l)
    (done : Composition.execute (spec addr) x.input = .done v)
    (done' : Composition.execute (spec addr) y.input = .done v')
    (first : Captured (instrument actual) addr x v last t b w)
    (second : Captured (instrument actual) addr y v' last' t' b' w') :
    v = v' ∧ last = last' ∧ t = t' ∧ b = b' ∧ w = w' := by
  obtain ⟨⟨_,_,_,events⟩,connected,⟨s,init,log⟩,selected,_⟩ := first
  obtain ⟨⟨_,_,_,events'⟩,_,⟨s',init',log'⟩,selected',_⟩ := second
  obtain ⟨setup',remaining⟩ := Foundations.ReplayHost.start_congr (b := y.host)
    (plan := x.schedule.plan []) limit init (grid 0 (Nat.succ_pos _)) (time 0)
  rw [← cfg] at init'
  obtain rfl := Spec.Partial.done.inj (setup'.symm.trans init')
  have cmds := Bridge.schedule_calls (p := x.schedule) (past := []) (execute_iff.mp done).1
  have live : last.stage ≠ .failed := by rw [connected]; intro bad; cases bad
  have prior : Possible Total (core s) := by
    obtain ⟨rng,rfl⟩ := started (x := x) init
    exact ⟨x.config,[],[],[],init_total _ rng⟩
  have path' : Branch (x.schedule.plan []) v'.log v'.world := by
    rw [plan]
    exact (execute_iff.mp done').1
  obtain ⟨rfl,logs,worlds,rfl⟩ := replay_log time grid (execute_iff.mp done).1 path'
    remaining cmds prior live log log'
  rw [selected] at selected'
  cases selected'
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  have ev := events.symm.trans events'
  cases v
  cases v'
  congr

end Targets.Recorder

namespace Foundations.Authority
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources}

public theorem replay_flight (env : Conditional.Environment d plan en q) (a : d.Attacker)
    {u v : Ω} (hu : d.law.support u) (hv : d.law.support v)
    (same : ∀ i, Circuit.wire (authorityInput d.game en.book u) i =
      Circuit.wire (authorityInput d.game en.book v) i)
    (fixed : advice d plan u = advice d plan v)
    {x y : Observation} {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done x)
    (done' : Composition.execute (spec d.address) (d.game.sample a v).input = .done y)
    (first : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) x last t b w)
    (second : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a v) y last' t' b' w') :
    x = y ∧ last = last' ∧ t = t' ∧ b = b' ∧ w = w' ∧ d.game.log a u x = d.game.log a v y := by
  obtain ⟨pub,keys⟩ := env.registry.replay_input hu hv same
  obtain ⟨tapes,grid⟩ := Prod.mk.inj fixed
  obtain ⟨schedule,history⟩ := ReplayServer.replay env.server env.coins hu hv pub keys tapes a
  have time (k : Nat) : d.host u k .clock 0 / 10^9 = d.host v k .clock 0 / 10^9 :=
    (env.clock u hu k 0).trans ((congrArg (fun p => p.epoch) pub).trans (env.clock v hv k 0).symm)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Recorder.replay_capture
    (x := d.game.sample a u) (y := d.game.sample a v) (l := d.limits)
    (congrArg (fun p => p.cfg) pub) schedule time
    (fun k hk j hj => congrFun (congrFun grid ⟨k,hk⟩) ⟨j,hj⟩)
    (env.capacity a u hu) done done' first second
  exact ⟨rfl,rfl,rfl,rfl,rfl,history _⟩

end Foundations.Authority
end TlsAuthentication
