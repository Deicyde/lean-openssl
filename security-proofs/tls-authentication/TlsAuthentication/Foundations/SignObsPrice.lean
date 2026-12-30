module

public import TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Paying only for the used columns

The three tag wires, the handle, one width flag and 384 digest bits
need decision trees. The 98 common bytes still incur their full wire
address charges. Only the final answer needs a back circuit.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}


@[expose] public def frontGates (n depth base : Nat) :=
  base + gatesFor depth * count n

@[expose] public def frontBill (n depth base : Nat) :=
  bill n (frontGates n depth base) (headCount n)

@[expose] public def askBill (n depth base : Nat) :=
  frontBill n depth base + bill n 0 3

@[expose] public def lastBill (n depth base : Nat) :=
  frontBill n depth base + bill n (backCost 2048 depth base) (tailCount 2048)

@[expose] public def Funded (l : Limits) (q : Resources) (depth base : Nat) : Prop :=
  frontGates q.endpoint depth base ≤ q.endpoint*q.endpoint ∧
  backCost 2048 depth base ≤ q.endpoint*q.endpoint ∧
  l.rounds * askBill q.endpoint depth base + lastBill q.endpoint depth base ≤ q.work

private theorem query {n : Nat} (low : 2^24 ≤ n) : 64*askBill n 5 24000 ≤ 47*n := by
  have enough : askBill n 5 24000 ≤ 153*Online.charge 708 n.log2 := by
    unfold askBill frontBill frontGates count bill headCount Online.charge
    rw [show gatesFor 5 = 76 by rfl,Nat.mul_add 153,← Nat.mul_assoc 153]
    generalize n.log2 = k
    have aux : 2*(24000+76*(k+389))+(1188+k)+(2*0+3) ≤ 153*(708+k) := by omega
    have comb := Nat.mul_le_mul_right (4*k+13) aux
    rw [Nat.add_mul] at comb
    omega
  have u := Online.growth 708 (64*153) 47 (by decide +kernel) low
  omega

private theorem signature_price {n : Nat} (low : 2^24 ≤ n) :
    bill n (backCost 2048 5 24000) (tailCount 2048) ≤ 17*n := by
  have aux := Online.growth 2557203 1 17 (by decide +kernel) low
  unfold bill backCost tailCount
  rw [show gatesFor 5 = 76 by rfl]
  unfold Online.charge at aux
  rw [Nat.add_mul] at aux
  have log : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega)
  have mul := Nat.mul_le_mul_left n.log2 (show 3 ≤ 4*n.log2+13 by omega)
  omega

private theorem room {n : Nat} (low : 2^24 ≤ n) :
    frontGates n 5 24000 ≤ n*n ∧ backCost 2048 5 24000 ≤ n*n := by
  have log := Nat.log2_le_self n
  have big := Nat.mul_le_mul_right n low
  unfold frontGates count backCost
  rw [show gatesFor 5 = 76 by rfl]
  omega

public theorem funded (cost : Adequate d plan en q) : Funded d.limits q 5 24000 := by
  have low : 2^24 ≤ q.endpoint := by
    have := cost.traffic
    have := cost.size.network
    omega
  refine ⟨(room low).1,(room low).2,?_⟩
  have unit := query low
  have bulk := Nat.mul_le_mul_left d.limits.rounds unit
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 47] at bulk
  have many := Nat.mul_le_mul_right q.endpoint cost.depth
  have sim := cost.simulation
  rw [Nat.mul_succ,Nat.mul_comm q.endpoint] at sim
  have ans := signature_price low
  unfold lastBill
  have le : frontBill q.endpoint 5 24000 ≤ askBill q.endpoint 5 24000 := Nat.le_add_right _ _
  omega

public theorem calibrated :
    Funded Calibration.network Calibration.resources 30 Calibration.resources.endpoint := by
  unfold Funded
  decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.Observed
