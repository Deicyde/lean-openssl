module

import TlsAuthentication.Composition
import all Implementation
import all Partial
import all HostComp
import all Init.Data.Rat.Basic

/-!
# Regression tests for adaptive composition

A stateful client reads a clock during setup, then twice per call. Each response determines
the next query or the final private world. One sample law mixes a covered execution, a loop,
and an execution explicitly excluded by the verification contract.
-/

namespace TlsAuthentication.Composition.Checks
open Spec

private inductive Mode where
  | normal | divergent | excluded
  deriving DecidableEq

private def clock (seed : Nat) (part : Nat) : Answers
  | .clock => fun index => seed + 10 * part + index
  | .randomByte => fun _ => 0

private def start : PartialComp Nat :=
  HostComp.call .clock fun n => .pure (.done n)

private def counter (init : Mode → PartialComp Nat) : Implementation Mode Nat Nat Nat where
  State := Nat
  setup := init
  step st q := HostComp.call .clock fun a => .call .clock fun b =>
    let next := st + q + a + b
    .pure (.done (next, next))
  extractEvents st := [st]

private def client := counter fun _ => start

private def reference := counter fun
  | .normal => start
  | .divergent => loops
  | .excluded => pure 0

private def adaptive : Plan Nat Nat Nat :=
  .ask 2 fun r => .ask (if r = 32 then 5 else 9) fun last => .stop last

private def trial (m : Mode) : Trial Mode Nat Nat Nat := ⟨m, clock 3, adaptive⟩

-- Setup gets 3. Calls read (13,14) and (23,24), preserving the accumulated state.
private theorem good (m : Mode) :
    execute client (trial m) = .done ⟨[(2, 32), (5, 84)], 84, [84]⟩ := by rfl

-- The same adaptive environment makes a different second call with a different clock.
example : execute client ⟨.normal, clock 0, adaptive⟩ =
    .done ⟨[(2, 23), (9, 73)], 73, [73]⟩ := by rfl

private theorem normal : execute reference (trial .normal) =
    .done ⟨[(2, 32), (5, 84)], 84, [84]⟩ := by rfl

private theorem divergent : execute reference (trial .divergent) = .loops := by rfl

private theorem excluded : execute reference (trial .excluded) =
    .done ⟨[(2, 29), (9, 85)], 85, [85]⟩ := by rfl

-- On the normal input the implementations agree for every host and call list.
-- The divergent case is covered by the assumptions but never returns from setup.
private def verified : VerifiedImplementation reference where
  impl := client
  assumptions := fun m _ _ _ _ => m ≠ .excluded
  correct := by
    intro cfg host calls rs es eligible hs
    cases cfg with
    | normal => exact hs
    | divergent =>
      obtain ⟨_, _, setup, _⟩ := run_iff.mp hs
      cases setup
    | excluded => exact (eligible rfl).elim

private theorem covered_iff (m : Mode) : Covered verified (trial m) ↔ m = .normal := by
  cases m with
  | normal => exact ⟨fun _ => rfl, fun _ => ⟨_, normal, by exact fun h => nomatch h⟩⟩
  | divergent =>
    unfold Covered
    rw [divergent]
    simp
  | excluded =>
    constructor
    · rintro ⟨_, _, h⟩
      exact (h rfl).elim
    · intro h
      contradiction

example : execute verified.impl (trial .normal) = execute reference (trial .normal) :=
  compose verified _ ((covered_iff _).mpr rfl)

-- Repeated weights for the normal mode sum to four. A zero-weight entry contributes nothing.
private def law : Law Mode :=
  ⟨[(.normal, 2), (.divergent, 1), (.excluded, 1), (.normal, 2), (.excluded, 0)], by decide⟩

private def event (_ : Mode) (v : View Nat Nat Nat Nat) : Prop := v.world = 84

private theorem implementation_probability :
    law.probability (Observed verified.impl trial event) = 1 := by
  rw [← law.probability_true]
  apply law.probability_congr
  exact fun m _ => ⟨fun _ => trivial, fun _ => ⟨_, good m, rfl⟩⟩

private theorem reference_probability : law.probability (Observed reference trial event) = 2 / 3 := by
  have eq : law.probability (Observed reference trial event) =
      law.probability (fun m => m = .normal) := by
    apply law.probability_congr
    intro m _
    cases m <;> simp [Observed, normal, divergent, excluded, event]
  rw [eq]
  simp [Law.probability, Law.mass, Law.total, law]
  <;> decide +kernel

private theorem uncovered_probability :
    law.probability (fun m => ¬ Covered verified (trial m)) = 1 / 3 := by
  simp [covered_iff, Law.probability, Law.mass, Law.total, law]
  <;> decide +kernel

-- The general bound is attained, and removing its exceptional term would be unsound.
example : law.probability (Observed verified.impl trial event) =
    law.probability (Observed reference trial event) +
      law.probability (fun m => ¬ Covered verified (trial m)) := by
  rw [implementation_probability, reference_probability, uncovered_probability]
  decide +kernel

example : law.probability (Observed reference trial event) <
    law.probability (Observed verified.impl trial event) := by
  rw [implementation_probability, reference_probability]
  decide +kernel

end TlsAuthentication.Composition.Checks
