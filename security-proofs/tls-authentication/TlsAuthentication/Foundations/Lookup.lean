module

public import TlsAuthentication.Foundations.LookupBytes
import all TlsAuthentication.Foundations.Extract

/-!
# Finite, costed interpolation by a NAND circuit

The input width counts the observable wires, not the length of an input.
Reading beyond the input still yields false. Two rows that differ only
by trailing false bits must specify the same output. The conclusion
accounts for all gate operands, the fixed output packet and their
self-delimiting length prefixes, including the case of an empty table.
-/

namespace TlsAuthentication.Foundations.Authority.Lookup
open Targets Circuit Spec.TlsConn

/-- One test of each row, then one selector per output bit. -/
@[expose] public def gateCount (width out rows : Nat) : Nat :=
  stride width * rows + stride rows * (8*out)

/-- Charge a list of addresses of known length with an inclusive upper
bound on each address. -/
@[expose] public def addressCost (n maximum : Nat) : Nat :=
  (natBits n).length + n * (natBits maximum).length

@[expose] public def budget (width out rows : Nat) : Nat :=
  let count := gateCount width out rows
  addressCost (2*count) (count + width + 2) + addressCost (8*out) count

private theorem addressCost_mono {m n x y : Nat} (count : m ≤ n) (addr : x ≤ y) :
    addressCost m x ≤ addressCost n y :=
  Nat.add_le_add (Extract.Replay.bits_mono count)
    (Nat.mul_le_mul count (Extract.Replay.bits_mono addr))

/-- A single bound may be used for a family of tables of different sizes. -/
public theorem budget_mono {width out x y : Nat} (h : x ≤ y) :
    budget width out x ≤ budget width out y := by
  have block : stride x ≤ stride y := Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _
  have count : gateCount width out x ≤ gateCount width out y :=
    Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ block)
  exact Nat.add_le_add
    (addressCost_mono (Nat.mul_le_mul_left 2 count)
      (Nat.add_le_add_right (Nat.add_le_add_right count width) 2))
    (addressCost_mono (Nat.le_refl _) count)

private theorem cost_le (indices : List Nat) (n maximum : Nat)
    (len : indices.length = n) (bounded : ∀ i ∈ indices, i ≤ maximum) :
    indicesSize indices ≤ addressCost n maximum := by
  subst n
  unfold indicesSize addressCost
  apply Nat.add_le_add_left
  induction indices with
  | nil => simp
  | cons i is ih =>
    have head := Extract.Replay.bits_mono (bounded i List.mem_cons_self)
    have tail := ih (fun j hj => bounded j (List.mem_cons_of_mem i hj))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add tail head

private theorem operand_length (code : Code) :
    (code.flatMap fun p => [p.1,p.2]).length = 2 * code.length := by
  induction code with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    change 2 + 2 * ps.length = 2 * (ps.length + 1)
    rw [Nat.mul_succ, Nat.add_comm]

public theorem gate_count (width out : Nat) (table : List Row) :
    (compile width out table).code.length = gateCount width out table.length :=
  network_length width table 0 (8*out)

/-- Size is bounded for every table, independently of its correctness.
The same statement covers missing rows and inconsistent input data. -/
public theorem size_le (width out : Nat) (table : List Row) :
    (compile width out table).size ≤ budget width out table.length := by
  unfold Extract.Replay.size budget
  apply Nat.add_le_add
  · apply cost_le
    · rw [operand_length, gate_count]
    · intro i hi
      obtain ⟨g, mem, addr⟩ := List.mem_flatMap.mp hi
      have uses := network_uses width table 0 (8*out) g mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at addr
      rcases addr with rfl | rfl
      · exact uses.1
      · exact uses.2
  · apply cost_le
    · rw [Extract.Replay.flat_length]
      simp only [compile, List.length_map, List.length_range]
    · intro i hi
      obtain ⟨vs, mem, addr⟩ := List.mem_flatMap.mp hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
      have lt := List.mem_range.mp hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp addr
      rw [Vector.length_toList] at hk
      simp only [addresses, Vector.getElem_toList, Vector.getElem_map, Vector.getElem_range]
      apply Nat.le_trans (Nat.mul_le_mul_left (stride table.length)
        (show 8*j+k ≤ 8*out by omega))
      exact Nat.le_add_left _ _

/-- The witness is the explicit compiler above. No search for an equivalent
player or assumption about the cost of executing the client is needed. -/
public theorem exists_replay (width out : Nat) (table : List Row)
    (fits : ∀ p ∈ table, p.2.length ≤ out)
    (separated : ∀ p ∈ table, ∀ q ∈ table, p.2 ≠ q.2 →
      ∃ i, i < width ∧ wire p.1 i ≠ wire q.1 i) :
    ∃ r : Extract.Replay, r.size ≤ budget width out table.length ∧
      ∀ p ∈ table, p.2 <+: r.bytes p.1 :=
  ⟨compile width out table, size_le width out table, correct width out table fits separated⟩

end TlsAuthentication.Foundations.Authority.Lookup
