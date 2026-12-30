module

public import TlsAuthentication.Foundations.CaGateStack
public import TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.CaPacketDisplacement
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.SignWireCost
import all TlsAuthentication.Foundations.Resources

/-! # Incremental cost of inlining a bounded endpoint

A call adds two constant gates and the operands of the relocated code.
There is no intermediate output packet. Referencing a result later
costs the actual address of that wire in the consuming instruction.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Lookup Exact Signatures.Order.Registers
open Packet.Fragments (fee)

variable {n : Nat} {c : Cost.Code} {earlier : Code} {pins : List Nat}

public theorem gate_count_fee (code : Code) : 6 * code.length ≤ fee code := by
  induction code with
  | nil => exact Nat.le_refl 0
  | cons g rest ih =>
    simp only [fee,operands,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    have price (j : Nat) : 3 ≤ (natBits j).length := by
      simp only [natBits,List.length_append,List.length_replicate,List.length_cons,
        List.length_nil,List.length_map,List.length_range]
      omega
    have := price g.1
    have := price g.2
    omega

public theorem gate_fee_le (c : Cost.Code) : fee c.gates ≤ c.size := by
  unfold Cost.Code.size indicesSize fee operands
  omega

private theorem overhead {n : Nat} (low : 2^26 ≤ n) :
    64 * (Packet.threshold n * (4*n.log2+18)) ≤ n ∧ 64 * (4*n.log2+18) ≤ Packet.threshold n := by
  have grow (k : Nat) : 64 * (8*(13+k)+22) ≤ 2^(13+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc 13 k 1,Nat.pow_succ]
      omega
  have nz : n ≠ 0 := by omega
  have log := (Nat.le_log2 nz).mpr low
  have step := grow (n.log2/2-13)
  rw [Nat.add_sub_of_le (by omega : 13 ≤ n.log2/2)] at step
  have h : 64 * (4*n.log2+18) ≤ Packet.threshold n := by unfold Packet.threshold; omega
  refine ⟨?_,h⟩
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  unfold Packet.threshold
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : n.log2/2+n.log2/2 ≤ n.log2))
    (Nat.log2_self_le nz)

private theorem constant_fee (low : 2^24 ≤ n) (le : earlier.length ≤ 6*n) :
    32 * fee [(earlier.length,earlier.length),(0,0)] ≤ n := by
  have high : earlier.length.log2 ≤ (6*n).log2 := by
    apply (Nat.le_log2 (by omega : 6*n ≠ 0)).mpr
    by_cases z : earlier.length = 0
    · rw [z]; simp; omega
    exact Nat.le_trans (Nat.log2_self_le z) le
  obtain ⟨first,second⟩ := overhead (n := 6*n) (by omega)
  have add := Nat.mul_le_mul_left (Packet.threshold (6*n))
    (show 18 ≤ 4*(6*n).log2+18 by omega)
  simp only [fee,operands,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
    List.sum_cons,List.flatMap_nil,List.map_nil,List.sum_nil,natBits,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,List.length_map,List.length_range,
    show Nat.log2 0 = 0 from rfl]
  omega

public theorem stack_fee (low : 2^24 ≤ n) (size : c.size ≤ n)
    (le : earlier.length ≤ 6*n) (hs : ∀ i ∈ pins, i ≤ 6*n) :
    8 * fee (stack earlier c pins).gates ≤ 8 * fee earlier + 24 * fee c.gates + n := by
  have bound : ∀ i ∈ pins.map (·+2), i ≤ 6*n+2 := by
    intro i hi
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hi
    exact Nat.add_le_add_right (hs _ mem) _
  have count := gate_count_fee c.gates
  have paid := gate_fee_le c
  have pay := Packet.total_fee bound c.gates 0 (by omega)
  rw [Nat.sub_zero] at pay
  have tiny := (overhead (n := 6*n) (by omega)).1
  have init := constant_fee low le
  simp only [stack,Packet.Fragments.fee_append,relocated]
  change fee (relocate (pins.map (· + 2)) 0 c.gates) ≤
    3 * fee c.gates + Packet.threshold (6*n) * (4*(6*n).log2+18) at pay
  omega

end TlsAuthentication.Foundations.Authority.Machine
