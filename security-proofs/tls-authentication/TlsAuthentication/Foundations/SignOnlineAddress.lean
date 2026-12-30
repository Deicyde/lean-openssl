module

public import TlsAuthentication.Foundations.SignOnlineFeed
import all TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.SignWireRead
import all TlsAuthentication.Foundations.CaExactWires

/-!
# Address cost for projecting the entire online signing tape

The source may read a different input wire at every use. A gate in
position k can reference the original input only at addresses at least
k + 2. Thus the number of short addresses that might grow substantially
is bounded by the number of early gates. All other relocated addresses
cost at most eight times their original charge.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Circuit Authority Authority.Exact Authority.Lookup Registers

variable {n : Nat}

@[expose] public def clip (n : Nat) (pins : List Nat) : List Nat :=
  pins.map fun p => if p < n*n+2 then p else 0

public theorem clip_read (pins : List Nat) (bits : Bits) (len : bits.length ≤ n*n) :
    Exact.tape (clip n pins) bits = Exact.tape pins bits := by
  rw [Exact.tape,clip,List.map_map,Exact.tape]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  split
  · rfl
  · rename_i far
    rw [show wire (false :: true :: bits) p = false by
      rw [wire,List.getElem?_eq_none (by simp only [List.length_cons]; omega)]; rfl]
    rfl

private theorem bits (i : Nat) : (natBits i).length = 2*i.log2+3 := by
  simp only [natBits,List.length_append,List.length_cons,List.length_nil,
    List.length_map,List.length_range,List.length_replicate]
  omega

private theorem at_most (pins : List Nat) {k : Nat} (hk : k ≤ n) (i : Nat) :
    atGate (clip n pins) k i ≤ n*n+n+2 := by
  unfold atGate
  split
  · omega
  cases eq : (clip n pins)[i - (k+2)]? with
  | none => simp only [Option.getD_none]; omega
  | some p =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? eq)
    simp only [Option.getD_some]
    split <;> omega

private theorem height (low : 2^24 ≤ n) :
    (natBits (n*n+n+2)).length ≤ 4*n.log2+11 := by
  have nn : n ≤ n*n := Nat.le_mul_of_pos_left _ (by omega)
  have lt : n < 2^(n.log2+1) := Nat.lt_log2_self
  have mult := Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < n)
  have mult' := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < 2^(n.log2+1))
  have le : (n*n+n+2).log2 < n.log2+1+(n.log2+1)+1+1 := by
    apply (Nat.log2_lt (by omega : n*n+n+2 ≠ 0)).mpr
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_add]
    omega
  rw [bits]
  omega

private def early (n : Nat) := 2^(n.log2/3)
private def width (n : Nat) := 4*n.log2+11

private theorem early_bound (low : 2^24 ≤ n) :
    16 * (early n * width n) ≤ n := by
  have nz : n ≠ 0 := by omega
  have lg := (Nat.le_log2 nz).mpr low
  have grow (k : Nat) : 16*(12*(8+k)+19) ≤ 2^(2*(8+k)) := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [← Nat.add_assoc 8 k 1,Nat.mul_succ 2 (8+k),Nat.pow_add]
      omega
  have g := grow (n.log2/3-8)
  rw [Nat.add_sub_of_le (by omega : 8 ≤ n.log2/3)] at g
  have fee : 16*width n ≤ 2^(2*(n.log2/3)) := by unfold width; omega
  rw [Nat.mul_comm (early n),← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right (early n) fee)
  unfold early
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 2*(n.log2/3)+n.log2/3 ≤ n.log2))
    (Nat.log2_self_le nz)

private theorem charge (low : 2^24 ≤ n) (pins : List Nat) {k : Nat} (hk : k ≤ n) (i : Nat) :
    (natBits (atGate (clip n pins) k i)).length ≤
      8*(natBits i).length + (if k < early n then width n else 0) := by
  by_cases old : i < k+2
  · rw [atGate,ite_eq_left old]
    omega
  have high : (natBits (atGate (clip n pins) k i)).length ≤ width n :=
    Nat.le_trans (Extract.Replay.bits_mono (at_most pins hk i)) (height low)
  split
  · omega
  · rename_i later
    have bound : 2^(n.log2/3) ≤ i := Nat.le_trans (Nat.le_of_not_gt later) (by omega)
    have ge := (Nat.le_log2 (by omega : i ≠ 0)).mpr bound
    rw [bits i]
    unfold width at high
    omega

private def cost (c : Code) := ((operands c).map (fun j => (natBits j).length)).sum

private theorem amortized (low : 2^24 ≤ n) (pins : List Nat) (c : Code) (k : Nat)
    (space : k + c.length ≤ n) :
    (operands (relocate (clip n pins) k c)).length = (operands c).length ∧
    cost (relocate (clip n pins) k c) ≤ 8*cost c + (early n - k)*(2*width n) := by
  induction c generalizing k with
  | nil =>
    simp [relocate,operands,cost]
  | cons g gs ih =>
    rw [List.length_cons] at space
    obtain ⟨same,tail⟩ := ih (k+1) (by omega)
    have one := charge low pins (by omega : k ≤ n) g.1
    have two := charge low pins (by omega : k ≤ n) g.2
    simp only [cost,operands,relocate,List.flatMap_cons,List.cons_append,List.nil_append,
      List.length_cons,List.map_cons,List.sum_cons] at same tail ⊢
    refine ⟨by rw [same],?_⟩
    by_cases short : k < early n
    · rw [ite_eq_left short] at one two
      rw [show early n - k = (early n - (k+1))+1 by omega,Nat.succ_mul (early n - (k+1)) (2*width n)]
      omega
    · rw [ite_eq_right short] at one two
      rw [Nat.sub_eq_zero_of_le (by omega : early n ≤ k+1), Nat.zero_mul] at tail
      omega

public theorem network_charge (low : 2^24 ≤ n) (pins : List Nat) (r : Round)
    (price : r.size ≤ n) : 8 * indicesSize (operands (relocate (clip n pins) 0 r.code))
      ≤ 64*r.size + n := by
  have used := ReplayTable.operands r.code
  have base : indicesSize (operands r.code) ≤ r.size := by unfold operands Round.size; omega
  have space : 0 + r.code.length ≤ n := by unfold operands at base; omega
  obtain ⟨same,le⟩ := amortized low pins r.code 0 space
  rw [Nat.sub_zero,Nat.mul_left_comm] at le
  have small := early_bound low
  unfold cost at le
  rw [indicesSize,same]
  rw [indicesSize] at base
  omega

public theorem output_charge (low : 2^24 ≤ n) (pins : List Nat) {k : Nat} (hk : k ≤ n)
    (is : List Nat) :
    indicesSize (is.map (atGate (clip n pins) k)) ≤ is.length*(4*n.log2+13)+3 := by
  have bound (i) (hi : i ∈ is.map (atGate (clip n pins) k)) : i ≤ n*n+n+2 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact at_most pins hk j
  refine Nat.le_trans (Lookup.cost_le _ _ _ (List.length_map _) bound) ?_
  unfold addressCost
  have h := Nat.mul_le_mul_left is.length (height low)
  have head := Nat.log2_le_self is.length
  rw [bits is.length,show 4*n.log2+13 = 4*n.log2+11+2 by omega,Nat.mul_add is.length _ 2]
  omega

end TlsAuthentication.Foundations.Signatures.Order.Online
