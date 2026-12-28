module

public import TlsAuthentication.Foundations.OriginsSession
public import TlsAuthentication.Foundations.FiniteUnion

/-!
# Session loss accounting on a finite law

These estimates use support-wise coverage, one-sided game comparisons, and
finite unions. They do not require independence between the events or
nonzero mass for any individual guess.
-/

namespace TlsAuthentication.Foundations.Origins
open Composition

variable {Ω : Type}

private theorem event_le (d : Law Ω) {P Q : Ω → Prop}
    (h : ∀ ω, d.support ω → P ω → Q ω) : d.probability P ≤ d.probability Q := by
  have le := d.probability_le_add (P := P) (Q := Q) (Bad := fun _ => False)
    (fun ω hw _ => h ω hw)
  rwa [d.probability_false, Rat.add_zero] at le

private theorem event_union (d : Law Ω) {P Q R : Ω → Prop} {x y : Rat}
    (h : ∀ ω, d.support ω → P ω → Q ω ∨ R ω)
    (l : d.probability Q ≤ x) (r : d.probability R ≤ y) :
    d.probability P ≤ x + y := by
  have le := d.probability_le_add (P := P) (Q := Q) (Bad := R)
    (fun ω hw no p => (h ω hw p).resolve_right no)
  exact Rat.le_trans le (Rat.le_trans (Rat.add_le_add_right.mpr l) (Rat.add_le_add_left.mpr r))

/-- For a fixed channel guess, account once for exchange failure and
distinguishing, once for the key schedule, then for both directions of
each terminal test in the ideal schedule. -/
public theorem channel_union (d : Law Ω) (A F X X' K K' : Ω → Prop) (T : Nat → Ω → Prop)
    (e : Advantages) (tests : Nat) (fail dist : Rat)
    (start : ∀ ω, d.support ω → A ω → F ω ∨ X ω)
    (exchange : ∀ ω, d.support ω → X' ω → K ω)
    (schedule : ∀ ω, d.support ω → K' ω → ∃ j, j < 2 * tests ∧ T j ω)
    (failure : d.probability F ≤ fail)
    (gap : d.probability X ≤ d.probability X' + dist)
    (cost : fail + dist ≤ e.exchange)
    (keys : d.probability K ≤ d.probability K' + e.schedule)
    (terminal : ∀ j, j < 2 * tests → d.probability (T j) ≤ e.finished + e.record) :
    d.probability A ≤ e.exchange + e.schedule + (2 * (tests : Rat)) * (e.finished + e.record) := by
  have last := Rat.le_trans (event_le d schedule) (d.union_bound (2 * tests) T _ terminal)
  rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl] at last
  have k := Rat.le_trans (event_le d exchange) keys
  rw [Rat.add_comm] at k
  have x := Rat.le_trans gap (Rat.add_le_add_right.mpr k)
  have first := event_union d start failure x
  rw [Rat.add_comm _ dist, ← Rat.add_assoc] at first
  rw [Rat.add_assoc e.exchange]
  exact Rat.le_trans first (Rat.le_trans (Rat.add_le_add_right.mpr cost)
    (Rat.add_le_add_left.mpr (Rat.add_le_add_left.mpr last)))

/-- Combine two hash guesses and all channel guesses. The generator
comparison is charged once, outside both unions. -/
public theorem session_union (d : Law Ω) (A : Ω → Prop) (H C : Nat → Ω → Prop)
    (e : Advantages) (slots shares tests : Nat)
    (cover : ∀ ω, d.support ω → A ω →
      (∃ i, i < 2 ∧ H i ω) ∨ (∃ i, i < 12 * slots * (shares + 1) ∧ C i ω))
    (hash : ∀ i, i < 2 → d.probability (H i) ≤ e.hash)
    (channels : ∀ i, i < 12 * slots * (shares + 1) →
      d.probability (C i) ≤ e.exchange + e.schedule + (2 * (tests : Rat)) * (e.finished + e.record)) :
    d.probability A + e.generator ≤ sessionCost e slots shares tests := by
  have all := event_union d cover (d.union_bound 2 H _ hash)
    (d.union_bound (12 * slots * (shares + 1)) C _ channels)
  rw [Rat.natCast_mul, Rat.natCast_mul, show ((12 : Nat) : Rat) = 12 from rfl,
    show ((2 : Nat) : Rat) = 2 from rfl] at all
  unfold sessionCost
  dsimp only
  rw [Rat.add_comm (d.probability A), Rat.add_assoc e.generator]
  exact Rat.add_le_add_left.mpr all

end TlsAuthentication.Foundations.Origins
