module

public import TlsAuthentication.Foundations.GenFullIndexParts
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# Locating the first adaptive random-byte part from the setup row

The predictor receives no post-setup host bytes. It runs initialization
on the bounded setup grid, reconstructs the actual service schedule and
stops as soon as a call needs its first byte.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {u : Ω} {view : Observation}
  {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

@[expose] public def rowHost {width : Nat} (now : Nat) (row : Fin width → UInt8) : Spec.Answers
  | .clock, _ => now * 10^9
  | .randomByte, i => if h : i < width then row ⟨i,h⟩ else 0

@[expose] public def predictIndex (addr : Vector UInt8 4) (now : Nat)
    (p : Plan Call Result World) : Spec.Partial Spec.TlsConn.State → Nat
  | .done s => firstCall addr now p 0 s
  | .loops => 0

@[expose] public def firstIndex (d : Deployment Ω S) (en : Enrollment Ω)
    (a : d.Attacker) (seed : Bytes) (initial : S) (row : Fin d.limits.bytesPerPart → UInt8) : Nat :=
  let p := (en.generate seed).1
  let script := d.game.interpret d.limits.work a p
  let schedule := Targets.compile d.server script initial []
  predictIndex d.address p.epoch (schedule.plan [])
    ((setup d.address p.cfg).run.run (rowHost p.epoch row))

public theorem firstIndex_eq (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (hu : d.law.support u) {s : Spec.TlsConn.State}
    (init : (setup d.address (d.publicInput u).cfg).run.run (d.host u 0) = .done s) :
    firstIndex d en a (en.seed u) (d.initial u) (setupRow d u) =
      firstCall d.address (d.publicInput u).epoch ((d.game.sample a u).schedule.plan []) 0 s := by
  let copy := rowHost (d.publicInput u).epoch (setupRow d u)
  have time : d.host u 0 .clock 0 / 10^9 = copy .clock 0 / 10^9 := by
    have eq : d.host u 0 .clock 0 / 10^9 = (d.publicInput u).epoch := env.clock u hu 0 0
    rw [eq]
    exact (Nat.mul_div_cancel _ (by decide : 0 < 10^9)).symm
  have bytes (i : Nat) (hi : i < d.limits.bytesPerPart) :
      d.host u 0 .randomByte i = copy .randomByte i := by
    simp only [copy,rowHost,dite_eq_left hi,setupRow]
  obtain ⟨ok,_⟩ := ReplayHost.start_congr (b := fun _ => copy)
    (plan := (d.game.sample a u).schedule.plan []) (env.capacity a u hu) init bytes time
  unfold firstIndex
  rw [env.registry.sampled u hu]
  dsimp only
  change (setup d.address (d.publicInput u).cfg).run.run
    (rowHost (d.publicInput u).epoch (setupRow d u)) = .done s at ok
  rw [ok]
  rfl

public theorem indexed_capture (env : Conditional.Environment d plan en q)
    (hu : d.law.support u)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u)
      view last t b w) :
    ∃ g rs, Started d u g ∧ rs.map Receipt.event = events t ∧
      rs.length + volume rs = Meter.charges t ∧ Served d u g 0 0 rs last.rng ∧
      firstUse ⟨d.address,(d.publicInput u).epoch⟩ g rs =
        firstIndex d en a (en.seed u) (d.initial u) (setupRow d u) := by
  have clock (j : Nat) : d.host u j .clock 0 / 10^9 = (d.publicInput u).epoch :=
    env.clock u hu j 0
  obtain ⟨_,connected,⟨s,init,logged⟩,_⟩ := cap
  have setup := Generator.setup_rng init
  change (Rng.setup ⟨d.address,d.host u 0 .clock 0 / 10^9⟩ (d.publicInput u).cfg).run.run
    (d.host u 0) = .done s.rng at setup
  rw [clock] at setup
  obtain ⟨_,remaining⟩ := ReplayHost.start_congr (b := d.host u)
    (plan := (d.game.sample a u).schedule.plan []) (env.capacity a u hu) init
    (fun _ _ => rfl) rfl
  have cmds := Bridge.schedule_calls (p := (d.game.sample a u).schedule)
    (past := []) (execute_iff.mp done).1
  have live : last.stage ≠ .failed := by rw [connected]; intro bad; cases bad
  have prev : Recorder.Possible Recorder.Total (Recorder.core s) := by
    obtain ⟨rng,rfl⟩ := Recorder.started (x := d.game.sample a u) init
    exact ⟨_,[],[],[],Recorder.init_total _ rng⟩
  obtain ⟨rs,action,price,idx,replay⟩ :=
    Recorder.indexed_parts clock (execute_iff.mp done).1 remaining cmds prev live logged
  exact ⟨s.rng,rs,setup,action,price,replay 0 (Nat.le_refl 0) 0,
    idx.trans (firstIndex_eq env a hu init).symm⟩

public theorem capture_index (env : Conditional.Environment d plan en q) (a : d.Attacker) :
    ∃ index : Bytes → S → (Fin d.limits.bytesPerPart → UInt8) → Nat,
      ∀ u, d.law.support u → ∀ {view last t b w},
      Composition.execute (spec d.address) (d.game.sample a u).input = .done view →
      Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w →
      ∃ g rs, Started d u g ∧ rs.map Receipt.event = events t ∧
        rs.length + volume rs = Meter.charges t ∧ Served d u g 0 0 rs last.rng ∧
        firstUse ⟨d.address,(d.publicInput u).epoch⟩ g rs =
          index (en.seed u) (d.initial u) (setupRow d u) :=
  ⟨firstIndex d en a,fun _ hu _ _ _ _ _ done cap => indexed_capture env hu done cap⟩

end TlsAuthentication.Foundations.Generator.Machine
