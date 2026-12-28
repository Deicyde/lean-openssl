module

public import TlsAuthentication.Foundations.AuthGeneralTransfer
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Assembly
import all TlsAuthentication.Targets.Game
import all tls.Connection.State
import all tls.Connection
import all tls.Wire
import all tls.Wire.Presentation
import all Spec
import all HostComp
import all Partial

/-!
# Uniformity of CA extraction on the original support

Changing the underlying sample while retaining the CA wires and the
independent tape cannot remove an accepting run, change any captured
field or change which offsets satisfy the original CA predicate.

The second result factors replay through a public schedule and an
explicit finite replacement host. A representative is chosen for the
schedule only, before supplying any host bytes or inspecting success.
This is a statement about input dependence, with no representation
or size claim in the Boolean circuit model.
-/

namespace TlsAuthentication.Foundations.Authority.Stream
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {u v : Ω}
  {x : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight}

/-- Only the first experiment is assumed to terminate. -/
public theorem transfer_accepted (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (same : ∀ i, Circuit.wire (authorityInput d.game en.book u) i =
      Circuit.wire (authorityInput d.game en.book v) i)
    (fixed : advice d plan u = advice d plan v)
    (done : execute (spec d.address) (d.game.sample a u).input = .done x)
    (yes : (Call.connect, Result.ret 1) ∈ x.log)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) x last t b w) :
    execute (spec d.address) (d.game.sample a v).input = .done x ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a v) x last t b w ∧
    d.game.log a u x = d.game.log a v x ∧ d.publicInput u = d.publicInput v ∧
    en.book u = en.book v := by
  obtain ⟨pub,keys⟩ := env.registry.replay_input hu hv same
  obtain ⟨tapes,grid⟩ := Prod.mk.inj fixed
  obtain ⟨schedule,history⟩ := ReplayServer.replay env.server env.coins hu hv pub keys tapes a
  have time (k : Nat) : d.host u k .clock 0 / 10^9 = d.host v k .clock 0 / 10^9 :=
    (env.clock u hu k 0).trans ((congrArg (fun p => p.epoch) pub).trans (env.clock v hv k 0).symm)
  obtain ⟨done',_⟩ := Recorder.transfer (x := d.game.sample a u)
    (y := d.game.sample a v) (l := d.limits)
    (congrArg (fun p => p.cfg) pub) schedule time
    (fun k hk j hj => congrFun (congrFun grid ⟨k,hk⟩) ⟨j,hj⟩)
    (env.capacity a u hu) done cap
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a v).schedule) (past := [])
    (execute_iff.mp done').1).mpr yes
  obtain ⟨s',t',b',w',other⟩ := (Recorder.actual_recording d env.clock env.framing).all
    a v x sent hv done' world
  obtain ⟨_,rfl,rfl,rfl,rfl,_⟩ := replay_flight env a hu hv same fixed done done' cap other
  exact ⟨done',other,history _,pub,env.registry.replay_book env.enrollment hu hv same⟩

/-- Fixed seconds, the original finite grid, and zeros elsewhere. -/
@[expose] public def host (l : Limits) (epoch : Nat)
    (grid : Fin (l.rounds+1) → Fin l.bytesPerPart → UInt8) : Spec.Host :=
  fun k op j => match op with
    | .clock => epoch * 10^9
    | .randomByte =>
      if hk : k < l.rounds+1 then
        if hj : j < l.bytesPerPart then grid ⟨k,hk⟩ ⟨j,hj⟩ else 0
      else 0

/-- A public schedule is determined independently of the host grid.
This definition makes a semantic selection from the support. -/
public noncomputable def schedule (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (bits : Nat → Bool) (tape : Bytes) :
    Option (PublicInput × Schedule) := by
  classical
  let P := fun ω => d.law.support ω ∧
    (∀ i, Circuit.wire (authorityInput d.game en.book ω) i = bits i) ∧
    serviceTape d plan ω = tape
  exact if ok : ∃ ω, P ω then
    some (d.publicInput ok.choose, (d.game.sample a ok.choose).schedule) else none

public theorem schedule_exact (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (a : d.Attacker) :
    schedule d plan en a (Circuit.wire (authorityInput d.game en.book u)) (serviceTape d plan u) =
      some (d.publicInput u, (d.game.sample a u).schedule) := by
  unfold schedule
  dsimp only
  split
  · rename_i ok
    obtain ⟨hw,same,tape⟩ := ok.choose_spec
    obtain ⟨pub,keys⟩ := env.registry.replay_input hw hu same
    obtain ⟨sched,_⟩ := ReplayServer.replay env.server env.coins hw hu pub keys tape a
    rw [pub,sched]
  · rename_i no
    exact False.elim (no ⟨u,hu,fun _ => rfl,rfl⟩)

private def trial (d : Deployment Ω S) (z : Advice d)
    (sel : PublicInput × Schedule) : Sample :=
  ⟨sel.1.cfg,host d.limits sel.1.epoch z.2,sel.2⟩

/-- The same semantic simulator handles every offset and never asks
whether its candidate is issued, allowed, or a forgery. -/
public noncomputable def simulate (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (z : Advice d) (bits : Nat → Bool) :
    Option (Trace × Bytes) :=
  (schedule d plan en a bits z.1).bind (fun s => Recorder.reference d.address (trial d z s))

public noncomputable def answer (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (z : Advice d) (bits : Nat → Bool) (i : Nat) :
    Bytes :=
  let result := do
    let (steps,fed) ← simulate d plan en a z bits
    let bs ← recover d.limits steps fed
    return candidateAt bs i
  result.getD []

private theorem clock_second (l : Limits) (epoch k : Nat)
    (grid : Fin (l.rounds+1) → Fin l.bytesPerPart → UInt8) :
    host l epoch grid k .clock 0 / 10^9 = epoch :=
  Nat.mul_div_cancel _ (by decide : 0 < 10^9)

private theorem grid_byte (l : Limits) (epoch k j : Nat)
    (grid : Fin (l.rounds+1) → Fin l.bytesPerPart → UInt8)
    (hk : k < l.rounds+1) (hj : j < l.bytesPerPart) :
    host l epoch grid k .randomByte j = grid ⟨k,hk⟩ ⟨j,hj⟩ := by
  simp only [host,dite_eq_left hk,dite_eq_left hj]

private theorem selected {A B C : Type} (f : B → Option C) (g : A → B)
    {x : Option A} {a : A} (h : x = some a) :
    x.bind (fun b => f (g b)) = f (g a) := by subst x; rfl

private theorem reduce_simulate {z : Advice d} {bits : Nat → Bool}
    {p : PublicInput} {s : Schedule}
    (good : schedule d plan en a bits z.1 = some (p,s)) :
    simulate d plan en a z bits = Recorder.reference d.address (trial d z (p,s)) :=
  selected (Recorder.reference d.address) (trial d z) good

public theorem simulate_exact (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) {z : Advice d} (fixed : advice d plan u = z)
    (done : execute (spec d.address) (d.game.sample a u).input = .done x)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) x last t b w) :
    simulate d plan en a z (Circuit.wire (authorityInput d.game en.book u)) =
      some (t,input x) := by
  subst z
  let y := trial d (advice d plan u) (d.publicInput u,(d.game.sample a u).schedule)
  have time (k : Nat) : d.host u k .clock 0 / 10^9 = y.host k .clock 0 / 10^9 := by
    exact (env.clock u hu k 0).trans
      (clock_second d.limits (d.publicInput u).epoch k (hostGrid d u)).symm
  have grid (k : Nat) (hk : k < d.limits.rounds+1) (j : Nat) (hj : j < d.limits.bytesPerPart) :
      d.host u k .randomByte j = y.host k .randomByte j := by
    exact (grid_byte d.limits (d.publicInput u).epoch k j (hostGrid d u) hk hj).symm
  have replay := Recorder.transfer (x := d.game.sample a u) (y := y) (l := d.limits)
    rfl rfl time grid (env.capacity a u hu) done cap
  exact (reduce_simulate (z := advice d plan u) (schedule_exact env hu a)).trans replay.2

public theorem answer_exact (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) {z : Advice d} (fixed : advice d plan u = z)
    (done : execute (spec d.address) (d.game.sample a u).input = .done x)
    (yes : (Call.connect, Result.ret 1) ∈ x.log)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) x last t b w) (i : Nat) :
    answer d plan en a z (Circuit.wire (authorityInput d.game en.book u)) i =
      candidateAt w.certificate.body.items i := by
  have faithful := (Recorder.actual_recording d env.clock env.framing).records
  simp only [answer,simulate_exact env hu fixed done cap,Option.bind_eq_bind,Option.bind_some,
    recover_capture faithful hu done yes cap]
  rfl

/-- One offset suffices simultaneously on the entire class of inputs
with identical wires and advice, including samples not known a priori
to terminate. The player does not use a witness of a successful run. -/
public theorem uniform_denied (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) {z : Advice d} (fixed : advice d plan u = z)
    (done : execute (spec d.address) (d.game.sample a u).input = .done x)
    (yes : (Call.connect, Result.ret 1) ∈ x.log)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) x last t b w)
    (denied : ¬ (d.publicInput u).Allows (d.publicInput u).cfg.host w.key) :
    ∃ i, i < 16384 ∧ ∀ v, d.law.support v → advice d plan v = z →
      (∀ j, Circuit.wire (authorityInput d.game en.book u) j =
        Circuit.wire (authorityInput d.game en.book v) j) →
      execute (spec d.address) (d.game.sample a v).input = .done x ∧
      Captured (Recorder.instrument Recorder.actual) d.address
        (d.game.sample a v) x last t b w ∧
      ¬ (d.publicInput v).Allows (d.publicInput v).cfg.host w.key ∧
      (en.book v).Forgery
        (answer d plan en a z (Circuit.wire (authorityInput d.game en.book v)) i) := by
  obtain ⟨hit,i,lt,edge⟩ := denied_offset env hu done yes cap denied
  refine ⟨i,lt,?_⟩
  intro v hv held same
  obtain ⟨done',other,_,pub,book⟩ :=
    transfer_accepted env hu hv same (fixed.trans held.symm) done yes cap
  refine ⟨done',other,by rw [← pub]; exact denied,?_⟩
  rw [answer_exact env hv held done' yes other,← book]
  exact (edge t (List.prefix_refl _) (input x) (List.prefix_refl _) _ hit).2

end TlsAuthentication.Foundations.Authority.Stream
