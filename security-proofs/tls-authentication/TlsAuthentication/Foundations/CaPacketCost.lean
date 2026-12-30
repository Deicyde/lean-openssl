module

public import TlsAuthentication.Foundations.CaPacketBytes
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.ReplayCount

/-!
# Full address charges for a data-dependent TLS offset

A 16 KiB window and 14 stages use 7,340,032 NAND gates. The bound
below counts the addresses of both operands, including shifts, and
recomputes the length prefix of the entire extended circuit.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Lookup Extract

private theorem overhead {n : Nat} (low : 2^24 ≤ n) :
    14680065 * (natBits (3*n+2)).length ≤ 51*n := by
  have grow (k : Nat) : 14680065 * (2*(24+k)+9) ≤ 51*2^(24+k) := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [← Nat.add_assoc 24 k 1,Nat.pow_succ,← Nat.mul_assoc 51]
      omega
  have nz : n ≠ 0 := by omega
  have log := (Nat.le_log2 nz).mpr low
  have arith := grow (n.log2-24)
  rw [Nat.add_sub_of_le log] at arith
  have high : (3*n+2).log2 < n.log2+1+1+1 := by
    apply (Nat.log2_lt (by omega : 3*n+2 ≠ 0)).mpr
    have : n < 2^(n.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have body := Nat.log2_self_le nz
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    List.length_map,List.length_range]
  omega

private theorem append_cost {n : Nat} (low : 2^24 ≤ n) (a b : List Nat)
    (len : a.length ≤ 2*n) (count : b.length = 14680064)
    (bounded : ∀ j ∈ b, j ≤ 3*n+2) :
    indicesSize (a ++ b) ≤ indicesSize a + 51*n := by
  have body := cost_le b _ _ count bounded
  have head := Replay.bits_mono (a := a.length+b.length) (b := 3*n+2) (by omega)
  have price := overhead low
  simp only [indicesSize,addressCost,List.length_append,List.map_append,List.sum_append] at body ⊢
  rw [count] at body
  omega

private theorem output_cost {n : Nat} (low : 2^24 ≤ n) (slots : Nat) (size : slots ≤ 16384) :
    indicesSize (((List.range slots).map (addresses 4)).flatMap Vector.toList) + 54 ≤ n := by
  have charge : indicesSize (((List.range slots).map (addresses 4)).flatMap Vector.toList) ≤
      addressCost (8*slots) (n+n+2) := by
    apply cost_le
    · rw [Replay.flat_length,List.length_map,List.length_range]
    · intro i hi
      obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hi
      obtain ⟨j,range,rfl⟩ := List.mem_map.mp hv
      have lt := List.mem_range.mp range
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [Vector.length_toList] at hk
      simp only [addresses,Vector.getElem_toList,Vector.getElem_map,Vector.getElem_range]
      omega
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans charge
    (addressCost_mono (Nat.mul_le_mul_left 8 size) (Nat.le_refl _))) 54)
    (Exact.output_room low)

/-- Even after projecting live input wires, the payment reserves a full
endpoint for output and 51 endpoints for the offset circuit. -/
public theorem projected_cost {n : Nat} (low : 2^24 ≤ n) (r : Replay) (off : Offset)
    (len : r.code.length ≤ n)
    (old : indicesSize (r.code.flatMap fun p => [p.1,p.2]) ≤ 9*n)
    (wired : ∀ i, source r.packet i ≤ n+n+2)
    (control : ∀ i ∈ off.toList, i ≤ n+n+2) :
    (shifted r off).size + 54 ≤ 61*n := by
  let next := barrel (8*16384) (source r.packet) 8 off.toList
  have length : next.length = 7340032 := by
    unfold next
    rw [barrel_length,Vector.length_toList]
  have bound : Uses next (3*n+2) := by
    apply (barrel_uses _ _ wired _ control).weaken
    rw [Vector.length_toList]
    omega
  let ops := fun (code : Code) => code.flatMap (fun p => [p.1,p.2])
  have oldLen : (ops r.code).length ≤ 2*n := by
    rw [show (ops r.code).length = _ from operand_length r.code]
    exact Nat.mul_le_mul_left _ len
  have charged : indicesSize (ops r.code ++ ops next) ≤ indicesSize (ops r.code) + 51*n := by
    refine append_cost low _ _ oldLen ?_ ?_
    · rw [show (ops next).length = _ from operand_length next,length]
    · intro i hi
      obtain ⟨g,mem,h⟩ := List.mem_flatMap.mp hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact (bound g mem).1
      · exact (bound g mem).2
  have total := output_cost low 16384 (Nat.le_refl _)
  simp only [ops] at charged
  simp only [shifted,Replay.size,List.flatMap_append]
  dsimp only [next] at charged
  omega

/-- The original circuit can occupy one full endpoint. Only its gate
list must be retained. Its former outputs are now internal registers. -/
public theorem shifted_cost {n : Nat} (low : 2^24 ≤ n) (r : Replay) (off : Offset)
    (old : indicesSize (r.code.flatMap fun p => [p.1,p.2]) ≤ n)
    (wired : ∀ i, source r.packet i ≤ n+n+2)
    (control : ∀ i ∈ off.toList, i ≤ n+n+2) :
    (shifted r off).size + 54 ≤ 65*n := by
  have paid := projected_cost low r off (Nat.le_trans (ReplayTable.operands _) old)
    (Nat.le_trans old (by omega)) wired control
  omega

end TlsAuthentication.Foundations.Authority.Packet
