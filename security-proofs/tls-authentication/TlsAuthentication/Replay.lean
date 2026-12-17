module

public import Implementation
import all Implementation
import all Partial
import all HostComp

/-!
# Replaying a completed interaction through the fixed call interface

A state sequence witnesses the calls and replies of one client. The witness is local to that
client. Nothing requires a second implementation to use the same representation of state.
-/

namespace TlsAuthentication.Composition
open Spec

variable {C Q R E : Type}

/-- Index zero is reserved for setup. Call number `k` uses host part `k + 1`. -/
@[expose] public def stepAt (i : Implementation C Q R E) (host : Host) (k : Nat)
    (st : i.State) (q : Q) : Partial (i.State × R) :=
  (i.step st q).run.run (host (k + 1))

/-- Exactly the terminating steps of a client, with its own starting and ending states. -/
public inductive Plays (i : Implementation C Q R E) (host : Host) :
    Nat → i.State → List Q → List R → i.State → Prop where
  | nil {k st} : Plays i host k st [] [] st
  | cons {k st q st' r qs rs last} (step : stepAt i host k st q = .done (st', r))
      (rest : Plays i host (k + 1) st' qs rs last) :
      Plays i host k st (q :: qs) (r :: rs) last

variable {i : Implementation C Q R E} {cfg : C} {host : Host}
  {qs : List Q} {rs : List R} {es : List E}

/-- The fold in `Implementation.run`, at an arbitrary call index and result prefix. -/
private def runFrom (i : Implementation C Q R E) (host : Host) (k : Nat)
    (st : i.State) (pre : List R) (qs : List Q) : Partial (List R × List E) := do
  let (last, results) ← (qs.zipIdx k).foldlM (init := (st, pre)) fun (s, acc) (q, j) => do
    let (s', r) ← stepAt i host j s q
    pure (s', acc ++ [r])
  pure (results, i.extractEvents last)

private theorem runFrom_cons {k : Nat} {st : i.State} {pre : List R} {q : Q} :
    runFrom i host k st pre (q :: qs) =
      match stepAt i host k st q with
      | .loops => .loops
      | .done (st', r) => runFrom i host (k + 1) st' (pre ++ [r]) qs := by
  unfold runFrom
  rw [List.zipIdx_cons, List.foldlM_cons]
  dsimp only
  cases stepAt i host k st q <;> rfl

private theorem plays_of_runFrom {k : Nat} {st : i.State} {pre : List R}
    (h : runFrom i host k st pre qs = .done (rs, es)) :
    ∃ last tail, Plays i host k st qs tail last ∧ rs = pre ++ tail ∧ i.extractEvents last = es := by
  induction qs generalizing k st pre with
  | nil =>
    change Partial.done (pre, i.extractEvents st) = .done (rs, es) at h
    cases h
    exact ⟨st, [], .nil, (List.append_nil _).symm, rfl⟩
  | cons q qs ih =>
    rw [runFrom_cons] at h
    cases step : stepAt i host k st q with
    | loops => rw [step] at h; cases h
    | done result =>
      obtain ⟨st', r⟩ := result
      rw [step] at h
      obtain ⟨last, tail, rest, eq, events⟩ := ih h
      exact ⟨last, r :: tail, .cons step rest, eq.trans (List.append_assoc _ _ _), events⟩

private theorem runFrom_of_plays {k : Nat} {st last : i.State}
    (h : Plays i host k st qs rs last) (pre : List R) :
    runFrom i host k st pre qs = .done (pre ++ rs, i.extractEvents last) := by
  induction h generalizing pre with
  | nil => rw [List.append_nil]; rfl
  | cons step _ ih =>
    rw [runFrom_cons, step]
    exact (ih _).trans (by rw [List.append_assoc]; rfl)

/-- Equivalence between Axiom's fixed-list run and a setup followed by individual steps.
The final event list is extracted from the same state that produced the last result. -/
public theorem run_iff :
    i.run cfg host qs = .done (rs, es) ↔
      ∃ st last, (i.setup cfg).run.run (host 0) = .done st ∧
        Plays i host 0 st qs rs last ∧ i.extractEvents last = es := by
  change ((i.setup cfg).run.run (host 0) >>= fun st => runFrom i host 0 st [] qs) = _ ↔ _
  cases start : (i.setup cfg).run.run (host 0) with
  | loops =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; cases h
  | done st =>
    change runFrom i host 0 st [] qs = _ ↔ _
    constructor
    · intro h
      obtain ⟨last, tail, rest, rfl, events⟩ := plays_of_runFrom h
      exact ⟨st, last, rfl, rest, events⟩
    · rintro ⟨_, last, eq, rest, rfl⟩
      cases eq
      exact runFrom_of_plays rest []

end TlsAuthentication.Composition
