module

public import TlsAuthentication.Foundations.SignBitsProgram
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Exact decision tree allowances

Every admissible resource vector can pay for 4096 initial gates on each
half, followed by two adaptive reads for each output bit. For the example
resource vector the depth can be raised to 27, with 2^34 initial gates.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base : Nat}


private theorem charge_bound {n w c : Nat}
    (h : 32039+104*w ≤ 13*c) :
    price n w 2 4096 ≤ 13*Online.charge c n.log2 := by
  unfold price bill frontCost backCost headCount tailCount Online.charge
  rw [show gatesFor 2 = 6 by rfl, Nat.mul_add 13, ← Nat.mul_assoc 13]
  generalize n.log2 = k
  have aux : 2*(4096+6*(1188+k))+(1188+k)+(2*(4096+6*(16+8*w))+(19+8*w))
      ≤ 13*(c+k) := by omega
  have comb := Nat.mul_le_mul_right (4*k+13) aux
  rw [Nat.add_mul] at comb
  omega

private theorem fits {n w : Nat} (low : 2^24 ≤ n) (width : w ≤ 65535) :
    Fits n w 2 4096 := by
  have log := Nat.log2_le_self n
  have big := Nat.mul_le_mul_right n low
  unfold Fits frontCost backCost headCount
  rw [show gatesFor 2 = 6 by rfl]
  omega

public theorem paid (cost : Adequate d plan en q) : Paid d.limits q 2 4096 65535 := by
  have low : 2^24 ≤ q.endpoint := by
    have := cost.traffic
    have := cost.size.network
    omega
  refine ⟨fits low (by decide), fits low (Nat.le_refl _), ?_⟩
  have small : 4*price q.endpoint 0 2 4096 ≤ q.endpoint := by
    have h := charge_bound (n := q.endpoint) (w := 0) (c := 2465) (by decide)
    have u := Online.growth 2465 52 1 (by decide +kernel) low
    omega
  have big : price q.endpoint 65535 2 4096 ≤ 45*q.endpoint :=
    Nat.le_trans (charge_bound (c := 526745) (by decide +kernel))
      (Online.growth 526745 13 45 (by decide +kernel) low)
  have bulk := Nat.mul_le_mul_left d.limits.rounds small
  rw [Nat.mul_left_comm] at bulk
  have depth := Nat.mul_le_mul_right q.endpoint cost.depth
  have sim := cost.simulation
  rw [Nat.mul_succ, Nat.mul_comm q.endpoint] at sim
  omega

public theorem calibrated : Paid Calibration.network Calibration.resources 27 (2^34) 65535 := by
  unfold Paid Fits
  decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
