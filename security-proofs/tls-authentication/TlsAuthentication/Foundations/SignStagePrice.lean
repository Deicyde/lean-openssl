module

public import TlsAuthentication.Foundations.SignGatesCompile
import all TlsAuthentication.Foundations.SignOnlineBill
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Targets.Adversary

/-!
# Per-round prices for the observed signing simulation

The fixed allowance is a quarter of the endpoint size in each half.
The variable allowance charges each network round once and is bounded
by four times the total size of the eligible program.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit BitsTest

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {n : Nat}

@[expose] public def stageBase (n : Nat) (r : Round) := 4*r.size + n/4

@[expose] public def stageBill (n : Nat) (r : Round) := questionBill n 5 (stageBase n r)

@[expose] public def finalBase (n : Nat) := n/4

@[expose] public def stageAnswer (n : Nat) := answerBill n 5 (finalBase n)

private theorem fixed_price (lower : 2^24 ≤ n) :
    64 * questionBill n 5 (finalBase n) ≤ 43*n := by
  have fields : questionBill n 5 (finalBase n) ≤ n/4 + 153 * Online.charge 396 n.log2 := by
    unfold questionBill measuredFront finalBase bill headCount count Online.charge
    rw [show gatesFor 5 = 76 by rfl,Nat.mul_add 153,← Nat.mul_assoc 153]
    generalize n.log2 = k
    have aux : 2*(76*(k+389))+(1188+k)+(2*0+3)+1 ≤ 153*(396+k) := by omega
    have comb := Nat.mul_le_mul_right (4*k+13) aux
    rw [Nat.add_mul _ 1,Nat.one_mul,Nat.add_mul _ (2*0+3)] at comb
    omega
  have grow := Online.growth 396 (64*153) 27 (by decide +kernel) lower
  omega

private theorem back_price (lower : 2^24 ≤ n) :
    measuredBack n 5 (finalBase n) ≤ 17*n := by
  have fields : measuredBack n 5 (finalBase n) ≤ n/4 + Online.charge 2509210 n.log2 := by
    unfold measuredBack finalBase bill tailCount Online.charge
    rw [show gatesFor 5 = 76 by rfl]
    generalize n.log2 = k
    have aux : 2*(76*(16+8*2048))+(19+8*2048)+1 ≤ 2509210+k := by omega
    have comb := Nat.mul_le_mul_right (4*k+13) aux
    rw [Nat.add_mul _ 1,Nat.one_mul] at comb
    generalize (2*(76*(16+8*2048))+(19+8*2048))*(4*k+13) = a at comb ⊢
    generalize (2509210+k)*(4*k+13) = b at comb ⊢
    omega
  have grow := Online.growth 2509210 4 67 (by decide +kernel) lower
  omega

private theorem combined_price (cost : Adequate d plan en q) :
    d.limits.rounds * questionBill q.endpoint 5 (finalBase q.endpoint) +
      4*q.endpoint + stageAnswer q.endpoint ≤ q.work := by
  have lower := low cost
  have one := fixed_price lower
  have last : stageAnswer q.endpoint ≤ 18*q.endpoint := by
    have back := back_price lower
    unfold stageAnswer answerBill
    unfold questionBill at one
    omega
  have bulk := Nat.mul_le_mul_left d.limits.rounds one
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 43] at bulk
  have many := Nat.mul_le_mul_right q.endpoint cost.depth
  have simulation := cost.simulation
  rw [Nat.mul_succ,Nat.mul_comm q.endpoint] at simulation
  omega

private theorem sum_price (n : Nat) (program : Program) :
    (program.map (stageBill n)).sum =
      program.length * questionBill n 5 (finalBase n) + 4 * Circuit.size program := by
  induction program with
  | nil => simp [Circuit.size]
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul rs.length 1 _,Nat.one_mul,
      show Circuit.size (r :: rs) = r.size + Circuit.size rs from rfl]
    have price : stageBill n r = 4*r.size + questionBill n 5 (finalBase n) := by
      unfold stageBill stageBase questionBill measuredFront finalBase
      omega
    omega

public theorem stage_bill (env : Conditional.Environment d plan en q) (a : d.Attacker) :
    (a.val.map (stageBill q.endpoint)).sum + stageAnswer q.endpoint ≤ q.work := by
  rw [sum_price]
  have price := combined_price env.cost
  have count := Nat.mul_le_mul_right (questionBill q.endpoint 5 (finalBase q.endpoint)) a.property.1
  have size := a.property.2
  have network := env.cost.size.network
  omega

private theorem front_room (lower : 2^24 ≤ n) :
    4*n + n/4 + gatesFor 5 * count n ≤ n*n := by
  have log : n.log2 + 389 ≤ 2*n := by
    have := Nat.log2_le_self n
    omega
  have square := Nat.mul_le_mul_right n (show 157 ≤ n by omega)
  unfold count
  rw [show gatesFor 5 = 76 by rfl]
  have cover := Nat.add_le_add (Nat.add_le_add_left (Nat.div_le_self n 4) (4*n))
    (Nat.mul_le_mul_left 76 log)
  rw [← Nat.succ_mul,← Nat.mul_assoc,← Nat.add_mul] at cover
  exact Nat.le_trans cover square

public theorem stage_room (env : Conditional.Environment d plan en q)
    {r : Round} (h : r.size ≤ q.endpoint) :
    stageBase q.endpoint r + gatesFor 5 * count q.endpoint ≤ q.endpoint*q.endpoint :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) _) _)
    (front_room (low env.cost))

public theorem stage_last_room (env : Conditional.Environment d plan en q) :
    Priced d.limits q 5 (finalBase q.endpoint) := by
  have lower := low env.cost
  refine ⟨?_,?_,?_⟩
  · exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) (front_room lower)
  · have square := Nat.mul_le_mul_right q.endpoint lower
    unfold finalBase
    rw [show gatesFor 5 = 76 by rfl]
    omega
  have price := combined_price env.cost
  unfold stageAnswer at price
  omega

end TlsAuthentication.Foundations.Signatures.Order.Observed
