module

public import TlsAuthentication.Foundations.ReplayTable
public import TlsAuthentication.Foundations.ReplayPositions
public import TlsAuthentication.Foundations.LookupProject
import all TlsAuthentication.Foundations.ReplayTable

/-!
# Interpolating required outputs on a sparse set of input wires

Only the keys that specify an output need to be distinguished. A single
set of coordinates suffices for all of them. The argument allows distinct
input lengths and collisions between zero-extended encodings.
-/

namespace TlsAuthentication.Foundations.Authority.ReplayTable
open Targets Circuit Composition

variable {Ω : Type} (d : Law Ω) (input : Ω → Bits) (R : Ω → Bytes → Prop)

private theorem projected_eq {indices : List Nat} {a b : Bits}
    (same : ∀ j, j < indices.length →
      wire (indices.map (wire a)) j = wire (indices.map (wire b)) j) :
    ∀ i ∈ indices, wire a i = wire b i := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
  simpa only [wire, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some] using same j hj

/-- Compress each table key by exactly the same list of input positions.
A row for a supported output still selects the required byte prefix. -/
public theorem sparse_rows (width n : Nat)
    (fits : ∀ ω, d.support ω → (input ω).length ≤ width)
    (outputs : ∀ ω, d.support ω → ∀ x, R ω x → x.length ≤ n)
    (unique : ∀ u v, d.support u → d.support v →
      (∀ i, wire (input u) i = wire (input v) i) → ∀ x y, R u x → R v y → x = y) :
    ∃ indices : List Nat, indices.length ≤ min width (rowCount d input R - 1) ∧
      (∀ i ∈ indices, i < width) ∧ ∃ rows : List Lookup.Row, rows.length = rowCount d input R ∧
      ∀ ω, d.support ω → ∀ x, R ω x →
        x <+: (Lookup.compile indices.length n rows).bytes (indices.map (wire (input ω))) := by
  obtain ⟨indices, nodup, small, range, distinguish⟩ :=
    positions_nodup (rowKeys d input R) width
  have limited : indices.length ≤ width := by
    have le : indices.length ≤ (List.range width).length := by
      apply nodup.length_le_of_subset
      intro i hi
      exact List.mem_range.mpr (range i hi)
    simpa only [List.length_range] using le
  let rows : List Lookup.Row := (rowKeys d input R).map fun key =>
    (indices.map (wire key), answer d input R key)
  refine ⟨indices, Nat.le_min.mpr ⟨limited, small⟩, range, rows, List.length_map _, ?_⟩
  have bounded : ∀ p ∈ rows, p.2.length ≤ n := by
    intro p hp
    obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ω, hw, _, hx⟩ := answer_ok d input R hk
    exact outputs ω hw _ hx
  have separated : ∀ p ∈ rows, ∀ q ∈ rows, p.2 ≠ q.2 →
      ∃ i, i < indices.length ∧ wire p.1 i ≠ wire q.1 i := by
    intro p hp q hq ne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, iu, hx⟩ := answer_ok d input R ha
    obtain ⟨v, hv, iv, hy⟩ := answer_ok d input R hb
    apply Classical.byContradiction
    intro no
    apply ne
    refine unique u v hu hv (extend_wires (fits u hu) (fits v hv) ?_) _ _ hx hy
    rw [iu, iv]
    refine distinguish a ha b hb (projected_eq ?_)
    intro i hi
    exact Classical.byContradiction (fun diff => no ⟨i, hi, diff⟩)
  intro ω hw x hx
  have hit := (mem_rowKeys d input R (input ω)).mpr ⟨ω, hw, rfl, x, hx⟩
  obtain ⟨v, hv, eq, hy⟩ := answer_ok d input R hit
  have same := unique ω v hw hv (by intro i; rw [eq]) _ _ hx hy
  exact Lookup.correct indices.length n rows bounded separated (indices.map (wire (input ω)), x)
    (List.mem_map.mpr ⟨input ω, hit, Prod.ext rfl same.symm⟩)

/-- Compile directly against the original input wires. Projected row keys
have at most one position per row after the first, and no position is
charged twice in the width of the lookup. -/
public theorem sparse_replay_min (width n : Nat)
    (fits : ∀ ω, d.support ω → (input ω).length ≤ width)
    (outputs : ∀ ω, d.support ω → ∀ x, R ω x → x.length ≤ n)
    (unique : ∀ u v, d.support u → d.support v →
      (∀ i, wire (input u) i = wire (input v) i) → ∀ x y, R u x → R v y → x = y) :
    ∃ r : Extract.Replay,
      r.size ≤ Lookup.projectBudget width (min width (rowCount d input R - 1)) n (rowCount d input R) ∧
      ∀ ω, d.support ω → ∀ x, R ω x → x <+: r.bytes (input ω) := by
  obtain ⟨indices, small, range, rows, count, complete⟩ :=
    sparse_rows d input R width n fits outputs unique
  have size := Lookup.project_size_le width indices n rows range
  rw [count] at size
  refine ⟨Lookup.project indices n rows,
    Nat.le_trans size (Lookup.projectBudget_mono small (Nat.le_refl _)), ?_⟩
  intro ω hw x hx
  rw [Lookup.project_bytes]
  exact complete ω hw x hx

/-- The sparse compiler's width bound depends on the number of required
rows. All actual input addresses still count toward the description size. -/
public theorem sparse_replay (width n : Nat)
    (fits : ∀ ω, d.support ω → (input ω).length ≤ width)
    (outputs : ∀ ω, d.support ω → ∀ x, R ω x → x.length ≤ n)
    (unique : ∀ u v, d.support u → d.support v →
      (∀ i, wire (input u) i = wire (input v) i) → ∀ x y, R u x → R v y → x = y) :
    ∃ r : Extract.Replay,
      r.size ≤ Lookup.projectBudget width (rowCount d input R - 1) n (rowCount d input R) ∧
      ∀ ω, d.support ω → ∀ x, R ω x → x <+: r.bytes (input ω) := by
  obtain ⟨r, size, complete⟩ := sparse_replay_min d input R width n fits outputs unique
  exact ⟨r, Nat.le_trans size
    (Lookup.projectBudget_mono (Nat.min_le_right _ _) (Nat.le_refl _)), complete⟩

/-- A common row bound can be used for any family of output relations. -/
public theorem sparse_replay_of_count (width n count : Nat)
    (fits : ∀ ω, d.support ω → (input ω).length ≤ width)
    (outputs : ∀ ω, d.support ω → ∀ x, R ω x → x.length ≤ n)
    (unique : ∀ u v, d.support u → d.support v →
      (∀ i, wire (input u) i = wire (input v) i) → ∀ x y, R u x → R v y → x = y)
    (bound : rowCount d input R ≤ count) :
    ∃ r : Extract.Replay,
      r.size ≤ Lookup.projectBudget width (count - 1) n count ∧
      ∀ ω, d.support ω → ∀ x, R ω x → x <+: r.bytes (input ω) := by
  obtain ⟨r, size, complete⟩ := sparse_replay d input R width n fits outputs unique
  exact ⟨r, Nat.le_trans size
    (Lookup.projectBudget_mono (Nat.sub_le_sub_right bound 1) bound), complete⟩

end TlsAuthentication.Foundations.Authority.ReplayTable
