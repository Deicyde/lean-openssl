module

public import TlsAuthentication.Foundations.CaBinPartition
public import TlsAuthentication.Foundations.CaBinCompact
public import TlsAuthentication.Foundations.CaBinRank
public import TlsAuthentication.Foundations.SignBitsPatterns

/-! # Deeper decisions for shorter certificates

Charge at depth four for the largest three fields. Each further doubling
of the rank permits one additional adaptive read per output bit.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order BitsTest
open Cut (Source rawFields Candidate Large binSlots binUpper binAt binLocator)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {r : Recorder}
  {i depth base count : Nat} {e : Advantages} {raw body : Bytes} {key : Key}


@[expose] public def rankDepth (i : Nat) := max 4 (3 + (i+1).log2)

@[expose] public def rankBudget (i : Nat) := 5002369 -
  (gatesFor (rankDepth i) * (16 + 8 * rankWidth i) + 4 * rankWidth i)

private theorem growth (n : Nat) : gatesFor (3+n) + 4 = 20 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,← ih]
    have eq : gatesFor (3+(n+1)) = 2 * gatesFor (3+n) + 4 := by
      rw [show 3+(n+1) = (2+n)+2 by omega,gatesFor,show 2+n+1 = 3+n by omega]
    omega

private theorem wider (i : Nat) (hi : i < 364) :
    (i+1) * (16 + 8 * rankWidth i) ≤ 131040 := by
  have small : i+1 ≤ 364 := hi
  have low : 40 ≤ 16380/(i+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
  have fit := Nat.mul_div_le 16380 (i+1)
  have value : rankWidth i + 5 = 16380/(i+1) := Nat.sub_add_cancel (by omega)
  have enough : 16 + 8 * rankWidth i ≤ 8 * (16380/(i+1)) := by omega
  refine Nat.le_trans (Nat.mul_le_mul_left _ enough) ?_
  rw [Nat.mul_left_comm]
  omega

public theorem rank_budget_min (hi : i < 364) : 217665 ≤ rankBudget i := by
  have width : rankWidth i ≤ 16384 :=
    Nat.le_trans (Nat.sub_le _ 5) (Nat.le_trans (Nat.div_le_self 16380 (i+1)) (by decide))
  unfold rankBudget rankDepth
  rcases Nat.le_total (3 + (i+1).log2) 4 with small | big
  · rw [Nat.max_eq_left small,show gatesFor 4 = 36 from rfl]
    omega
  rw [Nat.max_eq_right big]
  have large := growth (i+1).log2
  have low : 2^(i+1).log2 ≤ i+1 := Nat.log2_self_le (Nat.succ_ne_zero i)
  have le : gatesFor (3 + (i+1).log2) ≤ 20 * (i+1) := by omega
  have mul := Nat.mul_le_mul_right (16+8*rankWidth i) le
  rw [Nat.mul_assoc 20] at mul
  have bound := wider i hi
  omega

public theorem rank_price (cost : Adequate d plan en q) (hi : i < 364) :
    Affordable q (rankWidth i) (rankDepth i) (rankBudget i) := by
  apply price_at cost
  have bound := rank_budget_min hi
  unfold rankBudget at bound ⊢
  omega

@[expose] public def shortBins (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d) : Layout d plan q a z :=
  compact env a z fun _ _ _ hu src raw mem =>
    Nat.le_trans (by decide : 32 ≤ 40) (Cut.source_minimum env hu src raw mem)

public theorem short_price (env : Conditional.Environment d plan en q) (a : d.Attacker)
    (z : Advice d) (i : Nat) :
    let k := (binAt (i+8930)).1
    Affordable q ((shortBins env a z).width i) (binDepth k) (binDepthBudget k) :=
  bin_depth_price env.cost (Cut.bin_valid (i+8930)).1

end TlsAuthentication.Foundations.Authority.Machine
