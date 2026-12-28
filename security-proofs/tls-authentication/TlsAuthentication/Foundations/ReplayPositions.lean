module

public import TlsAuthentication.Targets.Adversary

/-!
# A sparse set of coordinates for finitely many inputs

When inserting a new row, all old rows matching it on the chosen wires
already agree on the whole charged range. One more wire therefore
suffices to distinguish the new row from this class, if necessary.
-/

namespace TlsAuthentication.Foundations.Authority.ReplayTable
open Targets.Circuit

private def Separates (xs : List Bits) (width : Nat) (indices : List Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ indices, wire x i = wire y i) →
    ∀ i, i < width → wire x i = wire y i

private theorem insert {xs : List Bits} {width : Nat} {is : List Nat} {x : Bits}
    (tail : Separates xs width is)
    (head : ∀ y ∈ xs, (∀ i ∈ is, wire x i = wire y i) →
      ∀ i, i < width → wire x i = wire y i) : Separates (x :: xs) width is := by
  intro a ha b hb eq i hi
  rcases List.mem_cons.mp ha with rfl | memA <;> rcases List.mem_cons.mp hb with rfl | memB
  · rfl
  · exact head b memB eq i hi
  · exact (head a memA (fun j hj => (eq j hj).symm) i hi).symm
  · exact tail a memA b memB eq i hi

/-- At most n-1 distinct wires suffice, even if different encodings
have identical zero-padded observations or rows are repeated. -/
public theorem positions_nodup (xs : List Bits) (width : Nat) :
    ∃ indices : List Nat, indices.Nodup ∧ indices.length ≤ xs.length - 1 ∧
      (∀ i ∈ indices, i < width) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ indices, wire x i = wire y i) →
        ∀ i, i < width → wire x i = wire y i := by
  induction xs with
  | nil =>
    exact ⟨[], List.nodup_nil, Nat.le_refl _, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨is, nodup, bound, range, tail⟩ := ih
    by_cases split : ∃ y ∈ xs, (∀ j ∈ is, wire x j = wire y j) ∧
        ∃ i, i < width ∧ wire x i ≠ wire y i
    · obtain ⟨y, hy, agree, i, hi, differ⟩ := split
      have used : 0 < xs.length := List.length_pos_of_mem hy
      refine ⟨i :: is, List.nodup_cons.mpr ⟨fun h => differ (agree i h), nodup⟩,
        by rw [List.length_cons, List.length_cons]; omega, ?_, insert ?_ ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact range j hj
      · intro a ha b hb eq
        exact tail a ha b hb (fun j hj => eq j (List.mem_cons_of_mem i hj))
      · intro z hz eq
        have yz := tail y hy z hz (fun j hj =>
          (agree j hj).symm.trans (eq j (List.mem_cons_of_mem i hj)))
        exact (differ ((eq i List.mem_cons_self).trans (yz i hi).symm)).elim
    · refine ⟨is, nodup, by rw [List.length_cons]; omega, range, insert tail ?_⟩
      intro y hy eq i hi
      exact Classical.byContradiction fun diff => split ⟨y, hy, eq, i, hi, diff⟩

/-- A fixed list of coordinates separates every pair distinguished
by any wire within the specified width. -/
public theorem positions (xs : List Bits) (width : Nat) :
    ∃ indices : List Nat, indices.length ≤ xs.length - 1 ∧
      (∀ i ∈ indices, i < width) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ indices, wire x i = wire y i) →
        ∀ i, i < width → wire x i = wire y i := by
  obtain ⟨is, _, proof⟩ := positions_nodup xs width
  exact ⟨is, proof⟩

end TlsAuthentication.Foundations.Authority.ReplayTable
