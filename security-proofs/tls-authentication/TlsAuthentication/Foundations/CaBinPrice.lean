module

public import TlsAuthentication.Foundations.CaExecBits
public import TlsAuthentication.Foundations.CaBinCount
import all TlsAuthentication.Foundations.SignOnlineBill
import all TlsAuthentication.Foundations.SignBitsInstruction
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignBitsLogic

/-!
# Width-dependent CA readout budgets

Charge every gate, the length field and the output wires using the
endpoint bound. At depth four each additional output byte costs 288
tree gates and the equivalent of four more gates for its addresses.
Shorter certificates may instead spend the savings on deeper trees.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Signatures.Order Signatures.Order.BitsTest

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {width depth base k : Nat}

/-- A sufficient budget valid at any depth for all adequate deployments. -/
public theorem price_at (cost : Adequate d plan en q)
    (charged : base + gatesFor depth * (16 + 8 * width) + 4 * width ≤ 5002369) :
    Affordable q width depth base := by
  have low : 2^24 ≤ q.endpoint := Nat.le_trans cost.traffic
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) cost.size.network))
  have room := Nat.mul_le_mul_right q.endpoint low
  have sim := Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth))
    cost.simulation
  have line := Online.growth 10004737 1 65 (by decide +kernel) low
  have bound : 2 * backCost width depth base + tailCount width + 3 ≤ 10004760 := by
    unfold backCost tailCount
    omega
  constructor
  · omega
  have prod := Nat.mul_le_mul_right (4*q.endpoint.log2+13) bound
  have more := Nat.mul_le_mul_right (4*q.endpoint.log2+13)
    ((Nat.le_log2 (by omega : q.endpoint ≠ 0)).mpr low)
  change 1 * ((10004737 + q.endpoint.log2) * (4*q.endpoint.log2+13) + 12) ≤ _ at line
  rw [Nat.add_mul] at line
  unfold bill
  rw [Nat.add_mul] at prod
  rw [Nat.mul_comm q.endpoint] at sim
  omega

@[expose] public def binBudget (width : Nat) := 5001793 - 292 * width

public theorem bin_budget_min (short : width ≤ 16384) : 217665 ≤ binBudget width := by
  unfold binBudget
  omega

public theorem bin_price (cost : Adequate d plan en q) (short : width ≤ 16384) :
    Affordable q width 4 (binBudget width) := by
  apply price_at cost
  rw [binBudget,show gatesFor 4 = 36 from rfl]
  omega

@[expose] public def binDepth (k : Nat) := max 4 (16-k)

@[expose] public def binDepthBudget (k : Nat) :=
  5002369 - (gatesFor (binDepth k) * (16 + 8 * Cut.binUpper k) + 4 * Cut.binUpper k)

private theorem depth_table : ∀ k : Fin 14, 217957 ≤ binDepthBudget k.val := by
  decide +kernel

public theorem bin_depth_min (hk : k < 14) : 217957 ≤ binDepthBudget k :=
  depth_table ⟨k,hk⟩

public theorem bin_depth_price (cost : Adequate d plan en q) (hk : k < 14) :
    Affordable q (Cut.binUpper k) (binDepth k) (binDepthBudget k) := by
  apply price_at cost
  have budget := bin_depth_min hk
  unfold binDepthBudget at budget ⊢
  omega

end TlsAuthentication.Foundations.Authority.Machine
