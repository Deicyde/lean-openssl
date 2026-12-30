module

public import TlsAuthentication.Foundations.CaGateCharge
import all TlsAuthentication.Foundations.CaGateCharge
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.CaPacketDisplacement
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.SignWireCost

/-!
# The cost of rewiring a stage on a quadratic input tape

A moved input address fits in twice the number of bits of the endpoint
size, plus a constant. Past the square-root cutoff the original operand
already pays for one quarter of this width. Only earlier gates need the
additional allowance, irrespective of the number of network rounds.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority Authority.Machine Authority.Exact Registers
open Authority.Packet.Fragments (fee)
open Authority.Packet (threshold)
open Authority.Lookup (Code)

variable {n : Nat} {c : Cost.Code} {earlier : Code} {pins : List Nat}

private theorem one_fee (low : 2^24 ≤ n) (hs : ∀ i ∈ pins, i ≤ n*n+n+2)
    {k : Nat} (hk : k ≤ n) (i : Nat) :
    (natBits (atGate pins k i)).length ≤
      4 * (natBits i).length + (if k < threshold n then 4*n.log2+7 else 0) := by
  by_cases old : i < k+2
  · rw [atGate,ite_eq_left old]
    omega
  have addr := Packet.relocated_address hs (show k ≤ n*n+n by omega) i
  have high : (atGate pins k i).log2 ≤ 2*n.log2+2 := by
    by_cases zero : atGate pins k i = 0
    · rw [zero,show Nat.log2 0 = 0 by rfl]; omega
    have lt : (atGate pins k i).log2 < (n.log2+1)+(n.log2+1)+1 := by
      apply (Nat.log2_lt zero).mpr
      have top : n+1 ≤ 2^(n.log2+1) := Nat.lt_log2_self
      have square := Nat.mul_le_mul top top
      rw [Nat.succ_mul,Nat.mul_succ] at square
      rw [Nat.pow_succ,Nat.pow_add]
      omega
    omega
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    List.length_map,List.length_range]
  split
  · omega
  · rename_i late
    unfold threshold at late
    have big := (Nat.le_log2 (by omega : n ≠ 0)).mpr low
    have lower := (Nat.le_log2 (by omega : i ≠ 0)).mpr
      (show 2^(n.log2/2) ≤ i by omega)
    omega

private theorem total_fee (low : 2^24 ≤ n) (hs : ∀ i ∈ pins, i ≤ n*n+n+2)
    (code : Code) (k : Nat) (size : k+code.length ≤ n) :
    fee (relocate pins k code) ≤
      4 * fee code + (threshold n - k) * (8*n.log2+14) := by
  induction code generalizing k with
  | nil =>
    simp only [fee,operands,relocate,List.flatMap_nil,List.map_nil,List.sum_nil]
    omega
  | cons g rest ih =>
    rw [List.length_cons] at size
    have sub := ih (k+1) (by omega)
    have left := one_fee low hs (show k ≤ n by omega) g.1
    have right := one_fee low hs (show k ≤ n by omega) g.2
    simp only [fee,operands,relocate,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons] at sub ⊢
    by_cases small : k < threshold n
    · rw [show threshold n-k=threshold n-(k+1)+1 by omega,Nat.succ_mul (threshold n-(k+1))]
      rw [ite_eq_left small] at left right
      omega
    · rw [ite_eq_right small] at left right
      rw [Nat.sub_eq_zero_of_le (by omega : threshold n ≤ k+1),Nat.zero_mul] at sub
      omega

private theorem early_budget (low : 2^24 ≤ n) :
    16 * (threshold n * (8*n.log2+14)) ≤ n := by
  have grow (k : Nat) : 16*(16*(12+k)+22) ≤ 2^(12+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc 12 k 1,Nat.pow_succ]
      omega
  have nz : n ≠ 0 := by omega
  have log := (Nat.le_log2 nz).mpr low
  have step := grow (n.log2/2-12)
  rw [Nat.add_sub_of_le (by omega : 12 ≤ n.log2/2)] at step
  have h : 16 * (8*n.log2+14) ≤ threshold n := by unfold threshold; omega
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  unfold threshold
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : n.log2/2+n.log2/2 ≤ n.log2))
    (Nat.log2_self_le nz)

public theorem stage_fee_square (low : 2^24 ≤ n) (size : c.size ≤ n)
    (le : earlier.length ≤ 6*n) (hs : ∀ i ∈ pins, i ≤ n*n+n) :
    8 * fee (stack earlier c pins).gates ≤ 8 * fee earlier + 32 * fee c.gates + n := by
  have bound : ∀ i ∈ pins.map (·+2), i ≤ n*n+n+2 := by
    intro i hi
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hi
    exact Nat.add_le_add_right (hs _ mem) _
  have count := gate_count_fee c.gates
  have paid := gate_fee_le c
  have pay := total_fee low bound c.gates 0 (by omega)
  rw [Nat.sub_zero] at pay
  have init := Authority.Machine.constant_fee low le
  have tiny := early_budget low
  simp only [stack,Packet.Fragments.fee_append,relocated]
  omega

end TlsAuthentication.Foundations.Signatures.Order.Observed
