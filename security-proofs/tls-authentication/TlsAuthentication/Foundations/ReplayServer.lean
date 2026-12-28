module

public import TlsAuthentication.Foundations.ReplayServerStep
public import TlsAuthentication.Foundations.Randomness

/-! # Replaying a complete adaptive service interaction

Slice the joint service tape into the prescribed ephemeral and signing
fields. The resulting relation on states is sufficient for both the
schedule compiled for the client and the server history reconstructed
from any given client log, including disclosure calls.
-/

namespace TlsAuthentication.Foundations.ReplayServer
open Targets Experiment Composition Spec.TlsConn

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S} {en : Enrollment Ω}
  {plan : ServicePlan S} {s t : S} {u v : Ω}

public theorem Agree.compile_eq (rel : Agree g.server plan s t) (honest : HonestServer g plan)
    (program : Script) (pending : History) :
    compile g.server program s pending = compile g.server program t pending := by
  induction program generalizing s t pending with
  | stop => rfl
  | client cmd next ih =>
    rw [compile, compile]
    exact congrArg (Schedule.issue (sends pending) cmd) (funext fun r => ih r rel [])
  | corrupt key next ih =>
    rw [compile, compile, rel.credential]
    exact ih _ rel _
  | server id packet next ih =>
    obtain ⟨left, reply, entries, h⟩ :
        ∃ l r e, g.server.receive s id packet = (l, r, e) := ⟨_, _, _, rfl⟩
    obtain ⟨right, reply', entries', k⟩ :
        ∃ l r e, g.server.receive t id packet = (l, r, e) := ⟨_, _, _, rfl⟩
    obtain ⟨rfl, rfl, again⟩ := rel.receive honest h k
    rw [compile, compile, h, k]
    exact ih _ again _

public theorem Agree.history_eq (rel : Agree g.server plan s t) (honest : HonestServer g plan)
    (program : Script) (log : List (Call × Result)) :
    history g.server program s log = history g.server program t log := by
  induction program generalizing s t log with
  | stop => rfl
  | client cmd next ih =>
    cases log with
    | nil => rfl
    | cons pair tail =>
      obtain ⟨call, reply⟩ := pair
      rw [history, history, ih reply rel tail]
  | corrupt key next ih =>
    rw [history, history, rel.credential, ih _ rel log]
  | server id packet next ih =>
    obtain ⟨left, reply, entries, h⟩ :
        ∃ l r e, g.server.receive s id packet = (l, r, e) := ⟨_, _, _, rfl⟩
    obtain ⟨right, reply', entries', k⟩ :
        ∃ l r e, g.server.receive t id packet = (l, r, e) := ⟨_, _, _, rfl⟩
    obtain ⟨rfl, rfl, again⟩ := rel.receive honest h k
    rw [history, history, h, k]
    dsimp only
    rw [ih reply again log]

private theorem separate {x y x' y' : Bytes} (len : x.length = x'.length)
    (eq : x ++ y = x' ++ y') : x = x' ∧ y = y' := by
  have a := congrArg (List.take x.length) eq
  have b := congrArg (List.drop x.length) eq
  rw [List.take_left, len, List.take_left] at a
  rw [List.drop_left, len, List.drop_left] at b
  exact ⟨a, b⟩

private theorem blocks {f f' j j' : Nat → Bytes} (is : List Nat)
    (lens : ∀ i ∈ is, (f i).length = (f' i).length ∧ (j i).length = (j' i).length)
    (eq : (is.flatMap fun i => f i ++ j i) = (is.flatMap fun i => f' i ++ j' i)) :
    ∀ i ∈ is, f i = f' i ∧ j i = j' i := by
  induction is with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨first, second⟩ := lens k List.mem_cons_self
    rw [List.flatMap_cons, List.flatMap_cons] at eq
    have size : (f k ++ j k).length = (f' k ++ j' k).length := by
      rw [List.length_append, List.length_append, first, second]
    obtain ⟨head, tail⟩ := separate size eq
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact separate first head
    exact ih (fun h hh => lens h (List.mem_cons_of_mem _ hh)) tail i mem

/-- Fixed field widths suffice to invert concatenation on every supported
service tape. Neither uniformity nor independence enters this step. -/
public theorem fields (coins : IndependentCoins d plan en)
    (hu : d.law.support u) (hv : d.law.support v)
    (tapes : serviceTape d plan u = serviceTape d plan v) :
    ∀ i, i < plan.slots →
      d.server.ephemeral (d.initial u) i = d.server.ephemeral (d.initial v) i ∧
      plan.signCoins (d.initial u) i = plan.signCoins (d.initial v) i := by
  unfold serviceTape at tapes
  intro i hi
  refine blocks _ ?_ tapes i (List.mem_range.mpr hi)
  intro k hk
  obtain ⟨l, r⟩ := coins.lengths u hu k (List.mem_range.mp hk)
  obtain ⟨l', r'⟩ := coins.lengths v hv k (List.mem_range.mp hk)
  exact ⟨l.trans l'.symm, r.trans r'.symm⟩

public theorem initial (honest : HonestServer d.game plan) (coins : IndependentCoins d plan en)
    (hu : d.law.support u) (hv : d.law.support v) (profile : d.publicInput u = d.publicInput v)
    (credentials : d.server.credential (d.initial u) = d.server.credential (d.initial v))
    (tapes : serviceTape d plan u = serviceTape d plan v) :
    Agree d.server plan (d.initial u) (d.initial v) := by
  obtain ⟨left, slots⟩ := honest.initial u hu
  obtain ⟨right, slots'⟩ := honest.initial v hv
  have same := fields coins hu hv tapes
  exact ⟨left.trans (profile.trans right.symm), credentials,
    fun i hi => (same i hi).1, fun i hi => (same i hi).2, fun i _ => (slots i).trans (slots' i).symm⟩

/-- All client continuations and all recorded server entries coincide.
This theorem makes no assumption that the client host tapes agree. -/
public theorem replay (honest : HonestServer d.game plan) (coins : IndependentCoins d plan en)
    (hu : d.law.support u) (hv : d.law.support v) (profile : d.publicInput u = d.publicInput v)
    (credentials : d.server.credential (d.initial u) = d.server.credential (d.initial v))
    (tapes : serviceTape d plan u = serviceTape d plan v) (a : d.Attacker) :
    (d.game.sample a u).schedule = (d.game.sample a v).schedule ∧
      ∀ view, d.game.log a u view = d.game.log a v view := by
  have rel := initial honest coins hu hv profile credentials tapes
  have same : d.game.script a u = d.game.script a v :=
    congrArg (d.game.interpret d.limits.work a) profile
  constructor
  · change compile d.game.server (d.game.script a u) (d.initial u) [] =
      compile d.game.server (d.game.script a v) (d.initial v) []
    rw [same]
    exact rel.compile_eq honest _ _
  · intro view
    unfold Game.log
    rw [same]
    exact rel.history_eq honest _ _

end TlsAuthentication.Foundations.ReplayServer
