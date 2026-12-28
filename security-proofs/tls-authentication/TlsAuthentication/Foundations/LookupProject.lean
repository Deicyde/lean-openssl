module

public import TlsAuthentication.Foundations.LookupProjectWire
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.Extract

/-!
# Sparse input selection for the finite replay compiler

The gate count depends on how many input wires are inspected. Operand
addresses are charged at the width needed to reach the original wires.
Neither a preliminary projection circuit nor a change of the public input
is required.
-/

namespace TlsAuthentication.Foundations.Authority.Lookup
open Targets Circuit Spec.TlsConn

/-- The table keys are already projected. The evaluator receives the
original public bit string. No selection order or uniqueness is required. -/
@[expose] public def project (indices : List Nat) (out : Nat) (table : List Row) :
    Extract.Replay :=
  let r := compile indices.length out table
  {r with code := rewire indices 0 r.code}

private theorem packet_bound {k out : Nat} {table : List Row} {v : Vector Nat 8}
    (mem : v ∈ (compile k out table).packet) {i : Nat} (addr : i ∈ v.toList) :
    i ≤ gateCount k out table.length := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hj
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp addr
  rw [Vector.length_toList] at hb
  simp only [addresses, Vector.getElem_toList, Vector.getElem_map, Vector.getElem_range]
  exact Nat.le_trans (Nat.mul_le_mul_left (stride table.length)
    (show 8*j+b ≤ 8*out by omega)) (Nat.le_add_left _ _)

private theorem read_eq (xs ys : Bits) (is : List Nat)
    (agree : ∀ i ∈ is, wire xs i = wire ys i) :
    readNat xs is = readNat ys is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have tail := ih fun j hj => agree j (List.mem_cons_of_mem i hj)
    simp only [readNat, List.foldr_cons, agree i List.mem_cons_self] at tail ⊢
    rw [tail]

public theorem project_bytes (indices : List Nat) (out : Nat) (table : List Row) (x : Bits) :
    (project indices out table).bytes x =
      (compile indices.length out table).bytes (indices.map (wire x)) := by
  unfold Extract.Replay.bytes
  apply List.map_congr_left
  intro v hv
  unfold Extract.Replay.byte
  apply congrArg UInt8.ofNat
  apply read_eq
  intro i hi
  apply rewire_wire indices (compile indices.length out table).code x i
  rw [gate_count]
  exact Nat.lt_of_le_of_lt (packet_bound (k := indices.length) (out := out)
    (table := table) hv hi) (by omega)

/-- Both operand and packet charges include their list lengths. The
selected indices are paid for by the actual references to the input. -/
@[expose] public def projectBudget (width k out rows : Nat) : Nat :=
  let count := gateCount k out rows
  addressCost (2*count) (count + width + 2) + addressCost (8*out) count

public theorem projectBudget_mono {width out k k' r r' : Nat} (hk : k ≤ k') (hr : r ≤ r') :
    projectBudget width k out r ≤ projectBudget width k' out r' := by
  have step {a b : Nat} (h : a ≤ b) : stride a ≤ stride b :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _
  have count : gateCount k out r ≤ gateCount k' out r' :=
    Nat.add_le_add (Nat.mul_le_mul (step hk) hr) (Nat.mul_le_mul_right _ (step hr))
  exact Nat.add_le_add
    (addressCost_mono (Nat.mul_le_mul_left 2 count)
      (Nat.add_le_add_right (Nat.add_le_add_right count width) 2))
    (addressCost_mono (Nat.le_refl _) count)

public theorem project_size_le (width : Nat) (indices : List Nat) (out : Nat) (table : List Row)
    (bounded : ∀ i ∈ indices, i < width) :
    (project indices out table).size ≤ projectBudget width indices.length out table.length := by
  unfold Extract.Replay.size projectBudget
  apply Nat.add_le_add
  · apply cost_le
    · simp only [project, operand_length, rewire_length, gate_count]
    · intro i hi
      obtain ⟨g, mem, addr⟩ := List.mem_flatMap.mp hi
      have uses := rewire_uses bounded 0 (compile indices.length out table).code g mem
      rw [Nat.zero_add, gate_count] at uses
      simp only [List.mem_cons, List.not_mem_nil, or_false] at addr
      rcases addr with rfl | rfl
      · exact uses.1
      · exact uses.2
  · apply cost_le
    · rw [Extract.Replay.flat_length]
      simp only [project, compile, List.length_map, List.length_range]
    · intro i hi
      obtain ⟨v, mem, addr⟩ := List.mem_flatMap.mp hi
      exact packet_bound mem addr

end TlsAuthentication.Foundations.Authority.Lookup
