module

public import TlsAuthentication.Foundations.Oracle
import all TlsAuthentication.Foundations.LookupBytes
import all TlsAuthentication.Foundations.Extract

/-!
# Constant output from an oracle instruction

The gate-free circuit exposes false and true at addresses zero and one.
Each literal bit is represented by one such address. Both packet counts
encode the actual lengths, so no fixed payload cap is needed for correctness.
The size estimate charges every wire address and both instruction halves.
-/

namespace TlsAuthentication.Foundations.Oracle.CopyMove
open Targets Circuit Spec.TlsConn

@[expose] public def literal (width value : Nat) : Vector Nat width :=
  (Vector.range width).map fun i => if value.testBit i then 1 else 0

@[expose] public def round (tag index n : Nat) (bs : Bytes) : Circuit.Round where
  code := []
  tag := literal 3 tag
  argument := (literal n index).toList
  count := (literal (bs.length.log2 + 1) bs.length).toList
  packet := bs.map (fun b => literal 8 b.toNat)

@[expose] public def instruction (n : Nat) (m : Move) : Instruction :=
  ⟨round m.tag m.index n m.left, round 0 0 0 m.right⟩

@[expose] public def player (n : Nat) (m : Move) : Player :=
  ⟨[], instruction n m⟩

private theorem read_literal (input : Bits) (width value : Nat) (fit : value < 2^width) :
    readNat (gates input []) (literal width value).toList = value := by
  apply Authority.Lookup.read_exact
  · rwa [Vector.length_toList]
  · intro i hi
    simp only [literal, Vector.getElem_toList, Vector.getElem_map, Vector.getElem_range]
    cases value.testBit i <;> rfl

private theorem read_packet (input : Bits) (tag index n : Nat) (bs : Bytes) :
    payload (gates input []) (round tag index n bs) = bs := by
  have count : bs.length < 2^(bs.length.log2 + 1) := by
    by_cases empty : bs.length = 0
    · rw [empty]; decide
    exact (Nat.log2_lt empty).mp (Nat.lt_succ_self _)
  simp only [payload, round, read_literal input _ _ count]
  rw [List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _), List.map_map]
  conv => rhs; rw [← List.map_id bs]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, read_literal input 8 b.toNat b.toNat_lt, UInt8.ofNat_toNat, id_eq]

public theorem eval (n : Nat) (m : Move) (tag : m.tag < 8) (idx : m.index < 2^n)
    (input : Bits) : Oracle.eval (instruction n m) input = m := by
  change Move.mk
    (readNat (gates input []) (literal 3 m.tag).toList)
    (readNat (gates input []) (literal n m.index).toList)
    (payload (gates input []) (round m.tag m.index n m.left))
    (payload (gates input []) (round 0 0 0 m.right)) = m
  rw [read_literal input 3 m.tag tag, read_literal input n m.index idx, read_packet, read_packet]

/-- The state is returned unchanged for every initial state and oracle. -/
public theorem run {X : Type} (n : Nat) (m : Move) (tag : m.tag < 8) (idx : m.index < 2^n)
    (input : Bits) (step : X → Move → X × Bits) (s : X) :
    Oracle.run (player n m) input step s = (s, m) :=
  congrArg (Prod.mk s) (eval n m tag idx input)

private theorem literal_small {n x i : Nat} (hi : i ∈ (literal n x).toList) : i ≤ 1 := by
  obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp hi
  simp only [literal, Vector.getElem_toList, Vector.getElem_map, Vector.getElem_range]
  split <;> decide

private theorem cost (is : List Nat) (small : ∀ i ∈ is, i ≤ 1) :
    indicesSize is = (natBits is.length).length + 3 * is.length := by
  unfold indicesSize
  apply congrArg (fun n => (natBits is.length).length + n)
  induction is with
  | nil => rfl
  | cons i is ih =>
    have one : (natBits i).length = 3 := by
      have bound := small i List.mem_cons_self
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    rw [List.map_cons, List.sum_cons, one, ih (fun j hj => small j (List.mem_cons_of_mem i hj)),
      List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem literal_cost (n x : Nat) :
    indicesSize (literal n x).toList ≤ 5*n + 3 := by
  rw [cost _ (fun _ h => literal_small h), Vector.length_toList]
  have := Nat.log2_le_self n
  simp only [natBits, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_map, List.length_range]
  omega

private theorem packet_cost (bs : Bytes) :
    indicesSize ((bs.map (fun b => literal 8 b.toNat)).flatMap Vector.toList) ≤
      26*bs.length + 9 := by
  have width : (8*bs.length).log2 ≤ bs.length + 3 := by
    by_cases zero : 8*bs.length = 0
    · rw [zero]; exact Nat.zero_le _
    apply Nat.le_of_lt
    apply (Nat.log2_lt zero).mpr
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := bs.length)) (by decide : 0 < 8)
  rw [cost, Authority.Extract.Replay.flat_length, List.length_map]
  · simp only [natBits, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    omega
  · intro i hi
    obtain ⟨v, hv, addr⟩ := List.mem_flatMap.mp hi
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact literal_small addr

private theorem round_cost (tag index n : Nat) (bs : Bytes) :
    (round tag index n bs).size ≤ 5*n + 31*bs.length + 74 := by
  have head := literal_cost 3 tag
  have arg := literal_cost n index
  have count := literal_cost (bs.length.log2 + 1) bs.length
  have len := Nat.log2_le_self bs.length
  have packet := packet_cost bs
  have empty : indicesSize [] = 3 := rfl
  simp only [Circuit.Round.size, round, List.flatMap_nil, empty]
  omega

public theorem size_le (n : Nat) (m : Move) :
    (instruction n m).size ≤ 5*n + 31*(m.left.length + m.right.length) + 148 := by
  have left := round_cost m.tag m.index n m.left
  have right := round_cost 0 0 0 m.right
  simp only [instruction, Instruction.size]
  omega

public theorem eligible_of_size {l : Limits} (n : Nat) (m : Move)
    (work : 5*n + 31*(m.left.length + m.right.length) + 148 ≤ l.work) :
    Oracle.Eligible l (player n m) := by
  refine ⟨Nat.zero_le _, ?_⟩
  change 0 + (instruction n m).size ≤ l.work
  rw [Nat.zero_add]
  exact Nat.le_trans (size_le n m) work

public theorem eligible {l : Limits} (n : Nat) (m : Move)
    (left : m.left.length ≤ 2^16) (right : m.right.length ≤ 2^16)
    (work : 6*n + 2^22 ≤ l.work) : Oracle.Eligible l (player n m) := by
  apply eligible_of_size
  omega

end TlsAuthentication.Foundations.Oracle.CopyMove
