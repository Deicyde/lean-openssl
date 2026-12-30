module

public import TlsAuthentication.Foundations.SignBitsProgram
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Exact decision tree allowances

For a 2048-byte signature cap the universal budget allows 11000 gates
per half and four adaptive reads per output bit. At the calibration point
these counts rise to 2^39 and 29. The cap must follow from verification.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base : Nat}


private theorem short_charge {n w c : Nat}
    (h : 131895+584*w ≤ 73*c) :
    price n w 4 11000 ≤ 73*Online.charge c n.log2 := by
  unfold price bill frontCost backCost headCount tailCount Online.charge
  rw [show gatesFor 4 = 36 by rfl, Nat.mul_add 73, ← Nat.mul_assoc 73]
  generalize n.log2 = k
  have aux : 2*(11000+36*(1188+k))+(1188+k)+(2*(11000+36*(16+8*w))+(19+8*w))
      ≤ 73*(c+k) := by omega
  have comb := Nat.mul_le_mul_right (4*k+13) aux
  rw [Nat.add_mul] at comb
  omega

private theorem short_fits {n w : Nat} (low : 2^24 ≤ n) (width : w ≤ 2048) :
    Fits n w 4 11000 := by
  have log := Nat.log2_le_self n
  have big := Nat.mul_le_mul_right n low
  unfold Fits frontCost backCost headCount
  rw [show gatesFor 4 = 36 by rfl]
  omega

public theorem paid_short (cost : Adequate d plan en q) : Paid d.limits q 4 11000 2048 := by
  have low : 2^24 ≤ q.endpoint := by
    have := cost.traffic
    have := cost.size.network
    omega
  refine ⟨short_fits low (by decide), short_fits low (Nat.le_refl _), ?_⟩
  have small : 8*price q.endpoint 0 4 11000 ≤ 7*q.endpoint := by
    have h := short_charge (n := q.endpoint) (w := 0) (c := 1807) (by decide)
    have u := Online.growth 1807 584 7 (by decide +kernel) low
    omega
  have big : price q.endpoint 2048 4 11000 ≤ 9*q.endpoint :=
    Nat.le_trans (short_charge (c := 18191) (by decide +kernel))
      (Online.growth 18191 73 9 (by decide +kernel) low)
  have bulk := Nat.mul_le_mul_left d.limits.rounds small
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 7] at bulk
  have depth := Nat.mul_le_mul_right q.endpoint cost.depth
  have sim := cost.simulation
  rw [Nat.mul_succ, Nat.mul_comm q.endpoint] at sim
  omega

public theorem calibrated_short : Paid Calibration.network Calibration.resources 29 (2^39) 2048 := by
  unfold Paid Fits
  decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
