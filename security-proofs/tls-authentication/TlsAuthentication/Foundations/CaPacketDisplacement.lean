module

public import TlsAuthentication.Foundations.CaPacketCost
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.ReplayCount

/-!
# Amortized cost of arbitrary input relocation

Early gates may name distant credential bits with very short original
addresses. After the first square-root-many gates every input address
already pays for at least half the logarithm of the endpoint size.
The total charge fits four endpoint descriptions, with no bound on
how far a pin moves within the allowed input.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Lookup Extract Exact Signatures.Order.Registers

@[expose] public def threshold (n : Nat) := 2^(n.log2/2)

private theorem early {n : Nat} (low : 2^24 ≤ n) :
    threshold n * (4*n.log2+18) ≤ n := by
  have grow (k : Nat) : 8*(12+k)+22 ≤ 2^(12+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc 12 k 1,Nat.pow_succ]
      omega
  have nz : n ≠ 0 := by omega
  have log := (Nat.le_log2 nz).mpr low
  have step := grow (n.log2/2-12)
  rw [Nat.add_sub_of_le (by omega : 12 ≤ n.log2/2)] at step
  have h : 4*n.log2+18 ≤ threshold n := by unfold threshold; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  unfold threshold
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : n.log2/2+n.log2/2 ≤ n.log2))
    (Nat.log2_self_le nz)

public theorem relocated_address {n : Nat} {pins : List Nat}
    (hs : ∀ i ∈ pins, i ≤ n+2) {k : Nat} (hk : k ≤ n) (i : Nat) :
    atGate pins k i ≤ n+n+2 := by
  unfold atGate
  split
  · omega
  cases eq : pins[i-(k+2)]? with
  | none => simp only [Option.getD_none]; omega
  | some p =>
    have le := hs p (List.mem_of_getElem? eq)
    simp only [Option.getD_some]
    omega

private theorem one_fee {n : Nat} {pins : List Nat}
    (hs : ∀ i ∈ pins, i ≤ n+2) {k : Nat} (hk : k ≤ n) (i : Nat) :
    (natBits (atGate pins k i)).length ≤
      3 * (natBits i).length + (if k < threshold n then 2*n.log2+9 else 0) := by
  by_cases old : i < k+2
  · rw [atGate,ite_eq_left old]
    omega
  have src := relocated_address hs hk i
  have high : (atGate pins k i).log2 ≤ n.log2+3 := by
    by_cases nz : atGate pins k i = 0
    · rw [nz,show Nat.log2 0 = 0 by rfl]; omega
    have alt : (atGate pins k i).log2 < n.log2+1+1+1 := by
      apply (Nat.log2_lt nz).mpr
      have : n < 2^(n.log2+1) := Nat.lt_log2_self
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    omega
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    List.length_map,List.length_range]
  split
  · omega
  · rename_i late
    unfold threshold at late
    have head : 1 ≤ i.log2 := (Nat.le_log2 (by omega : i ≠ 0)).mpr (by simp; omega)
    have lower := (Nat.le_log2 (by omega : i ≠ 0)).mpr
      (show 2^(n.log2/2) ≤ i by omega)
    omega

private def fee (c : Code) := ((operands c).map (fun i => (natBits i).length)).sum

private theorem total_fee {n : Nat} {pins : List Nat} (hs : ∀ i ∈ pins, i ≤ n+2)
    (c : Code) (k : Nat) (size : k+c.length ≤ n) :
    fee (relocate pins k c) ≤
      3 * fee c + (threshold n - k) * (4*n.log2+18) := by
  induction c generalizing k with
  | nil =>
    simp only [fee,operands,relocate,List.flatMap_nil,List.map_nil,List.sum_nil]
    omega
  | cons g rest ih =>
    rw [List.length_cons] at size
    have sub := ih (k+1) (by omega)
    have left := one_fee hs (show k ≤ n by omega) g.1
    have right := one_fee hs (show k ≤ n by omega) g.2
    simp only [fee,operands,relocate,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons] at sub ⊢
    by_cases small : k < threshold n
    · rw [show threshold n-k=threshold n-(k+1)+1 by omega,Nat.succ_mul (threshold n-(k+1))]
      rw [ite_eq_left small] at left right
      omega
    · rw [ite_eq_right small] at left right
      rw [Nat.sub_eq_zero_of_le (by omega : threshold n ≤ k+1),Nat.zero_mul] at sub
      omega

public theorem length_relocate (pins : List Nat) (k : Nat) (c : Code) :
    (relocate pins k c).length = c.length := by
  induction c generalizing k with
  | nil => rfl
  | cons g rest ih => rw [relocate,List.length_cons,List.length_cons,ih]

public theorem gate_price {n : Nat} {pins : List Nat} (low : 2^24 ≤ n)
    (hs : ∀ i ∈ pins, i ≤ n+2) (r : Round) (small : r.size ≤ n) :
    indicesSize (operands (relocate pins 0 r.code)) ≤ 4*n := by
  have count := ReplayTable.operands r.code
  unfold Round.size at small
  have pay := total_fee hs r.code 0 (by omega)
  have start := early low
  rw [Nat.sub_zero] at pay
  simp only [fee,operands] at pay
  rw [indicesSize,operands,operand_length,length_relocate]
  simp only [indicesSize,operand_length] at small
  omega

end TlsAuthentication.Foundations.Authority.Packet
