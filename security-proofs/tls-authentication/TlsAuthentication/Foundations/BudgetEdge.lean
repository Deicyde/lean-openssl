module

public import TlsAuthentication.Contract

/-!
# A boundary case of the original circuit budget

For any environment, the same data satisfy the environment with 4096
draws and precisely the printed simulation floor. CA and signature game
bounds remain true at that smaller work budget. This says nothing about
optimal circuit size, or the metering cost at the new draw limit.
-/

namespace TlsAuthentication.Conditional
open Foundations Targets

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

/-- Keep all local algorithm bounds, the entire deployment, and the class
of eligible network programs unchanged. -/
@[expose] public def floorResources (d : Deployment Ω S) (q : Resources) : Resources :=
  { q with draws := 4096, work := q.endpoint * (d.limits.rounds + 1) }

public theorem Environment.floor (env : Environment d plan en q) :
    Environment d plan en (floorResources d q) := by
  have net := env.cost.size.network
  have traffic := env.cost.traffic
  have room : 24 * 4096 ≤ q.endpoint * (d.limits.rounds + 1) :=
    Nat.le_trans (by omega : 24 * 4096 ≤ q.endpoint)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact { env with cost := ⟨env.cost.size, env.cost.exchange, env.cost.traffic, env.cost.depth,
    Nat.le_refl _, Nat.le_refl _, room, env.cost.shares⟩ }

public theorem Environment.floor_eligible (env : Environment d plan en q)
    {p : Oracle.Player} {n : Nat}
    (h : Oracle.Eligible ((floorResources d q).limits n) p) :
    Oracle.Eligible (q.limits n) p :=
  ⟨h.1, Nat.le_trans h.2 env.cost.simulation⟩

/-- This concerns only the inputs to the two stated obligations. It does
not assert that recalibration preserves delivery or the final risk target. -/
public theorem Environment.floor_inputs (env : Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (sig : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) :
    ∃ q' : Resources, Environment d plan en q' ∧ q'.endpoint = q.endpoint ∧
      q'.work = q'.endpoint * (d.limits.rounds + 1) ∧ q'.work ≤ q.work ∧
      AuthorityIntegrity d.game en.book (q'.limits 0) e.authority ∧
      SignatureSecurity d.game plan.signCoins plan.slots
        (q'.limits d.limits.rounds) e.signature :=
  ⟨floorResources d q, env.floor, rfl, rfl, env.cost.simulation,
    fun p h => ca p (env.floor_eligible h), fun p h => sig p (env.floor_eligible h)⟩

/-- In particular one cannot charge the full floor and then bill even
one extra description bit uniformly over all permitted environments. -/
public theorem Environment.no_uniform_reserve (env : Environment d plan en q) :
    ¬ (∀ q' : Resources, Environment d plan en q' →
      q'.endpoint * (d.limits.rounds + 1) + 1 ≤ q'.work) :=
  fun charge => Nat.not_succ_le_self _ (charge _ env.floor)

end TlsAuthentication.Conditional
