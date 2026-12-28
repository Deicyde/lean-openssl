module

public import TlsAuthentication.Foundations.Partition
public import TlsAuthentication.Foundations.Oracle

/-!
# Averaging distinguishing bounds over independent advice

Both tests use the same advice cell. Its mass multiplies the entire
inequality, so the total additive loss is exactly one copy of the bound.
The argument allows arbitrary, even nonuniform, independent advice.
-/

namespace TlsAuthentication.Composition.Law
open Foundations

variable {Ω α β : Type} (d : Law Ω)

private noncomputable def restricted (f : Ω → α) (P : Ω → Prop) (xs : List α) : Rat :=
  d.probability fun ω => f ω ∈ xs ∧ P ω

private theorem restricted_all (f : Ω → α) (P : Ω → Prop) :
    d.restricted f P (d.weights.map fun x => f x.1) = d.probability P := by
  apply d.probability_congr
  rintro ω ⟨n, h, _⟩
  exact ⟨And.right, fun hp => ⟨List.mem_map.mpr ⟨(ω,n), h, rfl⟩, hp⟩⟩

private theorem restricted_cons (f : Ω → α) (P : Ω → Prop) {a : α} {xs : List α}
    (fresh : a ∉ xs) :
    d.restricted f P (a :: xs) =
      d.probability (fun ω => f ω = a ∧ P ω) + d.restricted f P xs := by
  unfold restricted
  rw [d.probability_split (fun ω => f ω ∈ a :: xs ∧ P ω) (fun ω => f ω = a)]
  congr 1
  · exact d.probability_congr fun _ _ =>
      ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, List.mem_cons.mpr (.inl h.1), h.2⟩⟩
  · apply d.probability_congr
    intro ω _
    constructor
    · exact fun h => ⟨(List.mem_cons.mp h.2.1).resolve_left h.1, h.2.2⟩
    · exact fun h => ⟨fun eq => fresh (eq ▸ h.1), List.mem_cons.mpr (.inr h.1), h.2⟩

private theorem restricted_repeat (f : Ω → α) (P : Ω → Prop) {a : α} {xs : List α}
    (seen : a ∈ xs) : d.restricted f P (a :: xs) = d.restricted f P xs := by
  apply d.probability_congr
  intro ω _
  constructor
  · rintro ⟨h, hp⟩
    rcases List.mem_cons.mp h with eq | mem
    · exact ⟨eq.symm ▸ seen, hp⟩
    · exact ⟨mem, hp⟩
  · exact fun h => ⟨List.mem_cons.mpr (.inr h.1), h.2⟩

private theorem gap_add {x y u v z w ε : Rat} (left : x ≤ y + z * ε)
    (right : u ≤ v + w * ε) : x + u ≤ y + v + (z + w) * ε := by
  have le : x + u ≤ (y + z * ε) + (v + w * ε) :=
    Rat.le_trans (Rat.add_le_add_right.mpr left) (Rat.add_le_add_left.mpr right)
  rwa [Rat.add_assoc, ← Rat.add_assoc (z * ε), Rat.add_comm (z * ε) v,
    Rat.add_assoc v, ← Rat.add_assoc, ← Rat.add_mul] at le

/-- Assemble local bounds whose error is weighted by the probability of
each cell. The list of observed values can repeat and include null cells. -/
public theorem gap_by_cells (f : Ω → α) (P R : Ω → Prop) (ε : Rat)
    (cells : ∀ a, d.probability (fun ω => f ω = a ∧ P ω) ≤
      d.probability (fun ω => f ω = a ∧ R ω) + d.probability (fun ω => f ω = a) * ε) :
    d.probability P ≤ d.probability R + ε := by
  have aux (xs : List α) : d.restricted f P xs ≤
      d.restricted f R xs + d.restricted f (fun _ => True) xs * ε := by
    induction xs with
    | nil =>
      simp only [restricted, List.not_mem_nil, false_and, probability_false,
        Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl
    | cons a xs ih =>
      by_cases seen : a ∈ xs
      · simpa only [restricted_repeat _ _ _ seen] using ih
      · rw [restricted_cons _ _ _ seen, restricted_cons _ _ _ seen, restricted_cons _ _ _ seen]
        simp only [and_true]
        exact gap_add (cells a) ih
  have all := aux (d.weights.map fun e => f e.1)
  rwa [restricted_all, restricted_all, restricted_all, probability_true, Rat.one_mul] at all

private theorem selected_cell (f : Ω → α) (Q : α → Ω → Prop) (a : α) :
    d.probability (fun ω => f ω = a ∧ Q (f ω) ω) =
      d.probability (fun ω => f ω = a ∧ Q a ω) := by
  exact d.probability_congr fun _ _ =>
    ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, h.1.symm ▸ h.2⟩⟩

/-- Two tests with independent advice obey their fixed-advice bound.
Only behavior on the support matters. -/
public theorem selection_gap_of_joint (f : Ω → α) (g : Ω → β)
    (Q R : α → Ω → Prop) (ε : Rat)
    (bound : ∀ a, d.probability (Q a) ≤ d.probability (R a) + ε)
    (joint : ∀ a b, d.probability (fun ω => f ω = a ∧ g ω = b) =
      d.probability (fun ω => f ω = a) * d.probability (fun ω => g ω = b))
    (fixedQ : ∀ a u v, d.support u → d.support v → g u = g v → (Q a u ↔ Q a v))
    (fixedR : ∀ a u v, d.support u → d.support v → g u = g v → (R a u ↔ R a v)) :
    d.probability (fun ω => Q (f ω) ω) ≤ d.probability (fun ω => R (f ω) ω) + ε := by
  apply d.gap_by_cells f
  intro a
  rw [selected_cell, selected_cell, d.independent_event f g joint a (Q a) (fixedQ a),
    d.independent_event f g joint a (R a) (fixedR a), ← Rat.mul_add]
  exact Rat.mul_le_mul_of_nonneg_left (bound a) (d.probability_bounds _).1

/-- In particular, fix a player for each advice value and let each test
see only that player and the independently sampled tape. -/
public theorem test_gap (f : Ω → α) (g : Ω → β) (Q R : α → β → Prop) (ε : Rat)
    (bound : ∀ a, Oracle.Gap (d.probability fun ω => Q a (g ω))
      (d.probability fun ω => R a (g ω)) ε)
    (joint : ∀ a b, d.probability (fun ω => f ω = a ∧ g ω = b) =
      d.probability (fun ω => f ω = a) * d.probability (fun ω => g ω = b)) :
    Oracle.Gap (d.probability fun ω => Q (f ω) (g ω))
      (d.probability fun ω => R (f ω) (g ω)) ε :=
  ⟨d.selection_gap_of_joint f g (fun a ω => Q a (g ω)) (fun a ω => R a (g ω)) ε
      (fun a => (bound a).1) joint (fun _ _ _ _ _ e => by rw [e]) (fun _ _ _ _ _ e => by rw [e]),
   d.selection_gap_of_joint f g (fun a ω => R a (g ω)) (fun a ω => Q a (g ω)) ε
      (fun a => (bound a).2) joint (fun _ _ _ _ _ e => by rw [e]) (fun _ _ _ _ _ e => by rw [e])⟩

end TlsAuthentication.Composition.Law
