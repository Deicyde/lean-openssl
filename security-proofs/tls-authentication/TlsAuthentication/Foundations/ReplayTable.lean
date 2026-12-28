module

public import TlsAuthentication.Foundations.ReplayTableKeys
public import TlsAuthentication.Foundations.Lookup

/-!
# Finite interpolation of a partial output relation

The key domain is finite even when the sample type is infinite. A row
is required only when a supported sample specifies an output. Classical
choice selects the row values of an arbitrary propositional relation.
The circuit itself is the fixed NAND compiler in Lookup. Its charged size
depends explicitly on the number of rows.
-/

namespace TlsAuthentication.Foundations.Authority.ReplayTable
open Targets Circuit Composition
open scoped Classical

variable {Ω : Type} (d : Law Ω) (input : Ω → Bits) (R : Ω → Bytes → Prop)

/-- Equality on the charged range implies equality on every wire, since
both finite inputs end by the range bound. -/
public theorem extend_wires {a b : Bits} {width : Nat} (ha : a.length ≤ width)
    (hb : b.length ≤ width) (eq : ∀ i, i < width → wire a i = wire b i) :
    ∀ i, wire a i = wire b i := by
  intro i
  by_cases hi : i < width
  · exact eq i hi
  · have le := Nat.le_of_not_lt hi
    rw [wire, wire, List.getElem?_eq_none (Nat.le_trans ha le),
      List.getElem?_eq_none (Nat.le_trans hb le)]

private def realizes (key : Bits) (x : Bytes) : Prop :=
  ∃ ω, d.support ω ∧ input ω = key ∧ R ω x

private noncomputable def answer (key : Bits) : Bytes :=
  if h : ∃ x, realizes d input R key x then Classical.choose h else []

private theorem answer_ok {key : Bits} (hk : key ∈ rowKeys d input R) :
    realizes d input R key (answer d input R key) := by
  obtain ⟨ω, hw, eq, x, hx⟩ := (mem_rowKeys d input R key).mp hk
  have h : ∃ x, realizes d input R key x := ⟨x, ω, hw, eq, hx⟩
  rw [answer, dite_eq_left h]
  exact Classical.choose_spec h

private noncomputable def table : List Lookup.Row :=
  (rowKeys d input R).map (fun key => (key, answer d input R key))

private theorem table_sound {p : Lookup.Row} (hp : p ∈ table d input R) :
    ∃ ω, d.support ω ∧ input ω = p.1 ∧ R ω p.2 := by
  obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hp
  exact answer_ok d input R hk

/-- A single finite compiler covers every supported instance of the
relation. Inputs equal up to zero padding must specify the same output. -/
public theorem exists_replay (width n : Nat)
    (fits : ∀ ω, d.support ω → (input ω).length ≤ width)
    (outputs : ∀ ω, d.support ω → ∀ x, R ω x → x.length ≤ n)
    (unique : ∀ u v, d.support u → d.support v →
      (∀ i, wire (input u) i = wire (input v) i) → ∀ x y, R u x → R v y → x = y) :
    ∃ r : Extract.Replay, r.size ≤ Lookup.budget width n (rowCount d input R) ∧
      ∀ ω, d.support ω → ∀ x, R ω x → x <+: r.bytes (input ω) := by
  have bounded : ∀ p ∈ table d input R, p.2.length ≤ n := by
    intro p hp
    obtain ⟨ω, hw, _, hx⟩ := table_sound d input R hp
    exact outputs ω hw p.2 hx
  have separated : ∀ p ∈ table d input R, ∀ q ∈ table d input R, p.2 ≠ q.2 →
      ∃ i, i < width ∧ wire p.1 i ≠ wire q.1 i := by
    intro p hp q hq ne
    obtain ⟨u, hu, iu, hx⟩ := table_sound d input R hp
    obtain ⟨v, hv, iv, hy⟩ := table_sound d input R hq
    apply Classical.byContradiction
    intro no
    apply ne
    refine unique u v hu hv (extend_wires (fits u hu) (fits v hv) ?_) p.2 q.2 hx hy
    intro i hi
    rw [iu, iv]
    exact Classical.byContradiction (fun diff => no ⟨i, hi, diff⟩)
  obtain ⟨r, size, complete⟩ := Lookup.exists_replay width n (table d input R) bounded separated
  have count : (table d input R).length = rowCount d input R := List.length_map _
  rw [count] at size
  refine ⟨r, size, ?_⟩
  intro ω hw x hx
  have hit := (mem_rowKeys d input R (input ω)).mpr ⟨ω, hw, rfl, x, hx⟩
  obtain ⟨v, hv, eq, hy⟩ := answer_ok d input R hit
  have same := unique ω v hw hv (by intro i; rw [eq]) _ _ hx hy
  exact complete (input ω, x) (List.mem_map.mpr ⟨input ω, hit, Prod.ext rfl same.symm⟩)

/-- Coarser size bounds, for example one common input count for all
relations, can be substituted before choosing the circuit. -/
public theorem exists_replay_of_count (width n count : Nat)
    (fits : ∀ ω, d.support ω → (input ω).length ≤ width)
    (outputs : ∀ ω, d.support ω → ∀ x, R ω x → x.length ≤ n)
    (unique : ∀ u v, d.support u → d.support v →
      (∀ i, wire (input u) i = wire (input v) i) → ∀ x y, R u x → R v y → x = y)
    (bound : rowCount d input R ≤ count) :
    ∃ r : Extract.Replay, r.size ≤ Lookup.budget width n count ∧
      ∀ ω, d.support ω → ∀ x, R ω x → x <+: r.bytes (input ω) := by
  obtain ⟨r, size, works⟩ := exists_replay d input R width n fits outputs unique
  exact ⟨r, Nat.le_trans size (Lookup.budget_mono bound), works⟩

end TlsAuthentication.Foundations.Authority.ReplayTable
