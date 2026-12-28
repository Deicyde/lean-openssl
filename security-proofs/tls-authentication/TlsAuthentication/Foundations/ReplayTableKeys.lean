module

public import TlsAuthentication.Probability
public import TlsAuthentication.Targets.Adversary

/-!
# Counting the inputs on which a replay is required

Only positive-weight samples admitting a result contribute a key. The
count ignores repeated atoms and repeated encodings. Different encodings
with identical zero-extended observations may still share their result.
-/

namespace TlsAuthentication.Foundations.Authority.ReplayTable
open Targets Circuit Composition
open scoped Classical

variable {Ω : Type}

@[expose] public def distinct : List Bits → List Bits
  | [] => []
  | a :: xs => if a ∈ xs then distinct xs else a :: distinct xs

private theorem mem_distinct {x : Bits} {xs : List Bits} : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [distinct]
    split
    · rename_i ha
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ ha) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

private theorem distinct_nodup (xs : List Bits) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i ha
      exact List.nodup_cons.mpr ⟨fun h => ha (mem_distinct.mp h), ih⟩

variable (d : Law Ω) (input : Ω → Bits) (R : Ω → Bytes → Prop)

/-- A finite list of all and only the required input encodings. -/
@[expose] public noncomputable def rowKeys : List Bits :=
  distinct ((d.weights.filter fun w => decide (0 < w.2 ∧ ∃ x, R w.1 x)).map
    (fun w => input w.1))

public theorem mem_rowKeys (key : Bits) :
    key ∈ rowKeys d input R ↔ ∃ ω, d.support ω ∧ input ω = key ∧ ∃ x, R ω x := by
  rw [rowKeys, mem_distinct, List.mem_map]
  constructor
  · rintro ⟨⟨ω, n⟩, mem, eq⟩
    obtain ⟨hw, yes⟩ := List.mem_filter.mp mem
    obtain ⟨hn, answer⟩ := of_decide_eq_true yes
    exact ⟨ω, ⟨n, hw, hn⟩, eq, answer⟩
  · rintro ⟨ω, ⟨n, hw, hn⟩, eq, answer⟩
    exact ⟨(ω, n), List.mem_filter.mpr ⟨hw, decide_eq_true ⟨hn, answer⟩⟩, eq⟩

public theorem rowKeys_nodup : (rowKeys d input R).Nodup := distinct_nodup _

/-- Exact number of distinct supported encodings requiring a result. -/
@[expose] public noncomputable def rowCount : Nat := (rowKeys d input R).length

/-- A cover need not be minimal or free of duplicates. -/
public theorem rowCount_le_cover (xs : List Bits)
    (cover : ∀ ω, d.support ω → ∀ x, R ω x → input ω ∈ xs) :
    rowCount d input R ≤ xs.length := by
  apply (rowKeys_nodup d input R).length_le_of_subset
  intro k hk
  obtain ⟨ω, hw, rfl, x, h⟩ := (mem_rowKeys d input R k).mp hk
  exact cover ω hw x h

/-- A sample with no required result can also be included without
undercounting the table, giving a bound uniform in the relation. -/
@[expose] public noncomputable def inputCount : Nat := rowCount d input (fun _ _ => True)

public theorem rowCount_le_inputs : rowCount d input R ≤ inputCount d input := by
  apply rowCount_le_cover d input R (rowKeys d input (fun _ _ => True))
  intro ω hw _ _
  exact (mem_rowKeys _ _ _ _).mpr ⟨ω, hw, rfl, [], trivial⟩

public theorem rowCount_le_weights : rowCount d input R ≤ d.weights.length := by
  have le := rowCount_le_cover d input R (d.weights.map fun w => input w.1) (by
    rintro ω ⟨n, hw, _⟩ _ _
    exact List.mem_map.mpr ⟨(ω, n), hw, rfl⟩)
  rwa [List.length_map] at le

public theorem inputCount_le_weights : inputCount d input ≤ d.weights.length :=
  rowCount_le_weights d input _

end TlsAuthentication.Foundations.Authority.ReplayTable
