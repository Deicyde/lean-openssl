module

public import TlsAuthentication.Contract

/-!
# Numerical regression for the revised resource units

This is a *scalar* feasibility example with every primitive error and both
exceptional masses positive. It is not a witness for Realizable. In particular
it asserts no security of a concrete primitive or probability of a TLS run.
-/

namespace TlsAuthentication.Calibration
open Targets Foundations

@[expose] public def network : Limits := ⟨2^24, 64, 256⟩
@[expose] public def resources : Resources := ⟨2^40, 2^56, 2^16, 2⟩
@[expose] public def errors : Advantages :=
  let a : Rat := 1 / 2^64
  ⟨a,a,a,a,a,a,a,a⟩

@[expose] public def exampleBudget : Budget :=
  price 4 resources.shares (attempts network) errors (1 / 2^50) (1 / 2^50)

/-- Check the network, host and simulation dimensions separately from the
open circuit and game proofs. The old parameter already exceeded 2^19 here. -/
public theorem dimensions :
    2^19 ≤ resources.endpoint ∧
    network.work + network.rounds + 1 ≤ resources.endpoint ∧
    (network.rounds + 1) * network.bytesPerPart ≤ resources.endpoint ∧
    resources.endpoint * (network.rounds + 1) ≤ resources.work ∧
    4096 ≤ resources.draws ∧ 24 * resources.draws ≤ resources.work ∧
    attempts network = 699051 ∧ resources.records.rounds = 16 := by
  decide +kernel

/-- All four event prices and implementation coverage are strictly positive,
yet the total is below one tenth of the fixed limit. -/
public theorem feasible_arithmetic :
    errors.Nonnegative ∧ 0 < exampleBudget.transcript ∧ 0 < exampleBudget.pki ∧
    0 < exampleBudget.signature ∧ 0 < exampleBudget.session ∧ 0 < exampleBudget.coverage ∧
    exampleBudget.total < maxRisk / 10 ∧ exampleBudget.total < maxRisk ∧
    maxRisk < minDelivery ∧ minDelivery < 1 := by
  unfold Advantages.Nonnegative
  decide +kernel

/-- Even one percent of uncovered runs alone is too large for calibration. -/
public theorem rejects_weak_coverage {Ω S : Type} {d : Deployment Ω S}
    {plan : ServicePlan S} {en : Enrollment Ω}
    {v : Spec.TlsConn.VerifiedImplementation d.address}
    {q : Resources} {e : Advantages} {relay : d.Attacker}
    (weak : 1 / 100 ≤ uncovered d v) :
    ¬ Conditional.Instance d plan en v q e relay := by
  intro h
  have le := Conditional.coverage_le_total h.primitives.errors d v plan q
  exact Rat.not_lt.mpr (Rat.le_trans weak (Rat.le_trans le h.small))
    (by decide +kernel : maxRisk < 1 / 100)

end TlsAuthentication.Calibration
