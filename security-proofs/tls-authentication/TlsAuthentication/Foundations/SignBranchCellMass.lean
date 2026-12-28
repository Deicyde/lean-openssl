module

public import TlsAuthentication.Foundations.SignWireCredit

/-!
# Fixed-advice mass for a single signature branch

Retain only the desired value of the ServerHello inclusion flag. Project
supported required runs at the selected advice onto the actual enrollment
seed and signing blocks, then measure those pairs on the original law.
The player can earn credit even for pairs outside this projection.
-/

namespace TlsAuthentication.Foundations.Signatures.Credit
open Targets Targets.Recorder Composition Experiment Circuit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat} {a : d.Attacker} {z : Advice d} {flag : Bool}

@[expose] public def CellDemand (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d)
    (flag : Bool) (ω : Ω) : Prop :=
  ∃ u, d.law.support u ∧ advice d plan u = z ∧ Need d q a flag u ∧
    en.seed u = en.seed ω ∧ signingTapes d plan u = signingTapes d plan ω

public theorem cell_average (coins : IndependentCoins d plan en)
    (each : ∀ z, d.law.probability (CellDemand d plan en q a z flag) ≤ ε) :
    d.law.probability (Need d q a flag) ≤ ε := by
  refine d.law.selection_bound_of_joint (advice d plan)
    (fun u => (en.seed u,signingTapes d plan u)) _
    (fun z => CellDemand d plan en q a z flag) ε
    (fun u hu hit => ⟨u,hu,rfl,hit,rfl,rfl⟩) each coins.sign_grid ?_
  intro z u v _ _ eq
  obtain ⟨seed,tapes⟩ := Prod.mk.inj eq
  unfold CellDemand
  rw [seed,tapes]

public theorem cell_sub (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (z : Advice d) (flag : Bool) :
    d.law.probability (CellDemand d plan en q a z flag) ≤ d.law.probability
      (Order.Synthesis.demand d plan en q (instrument actual) a z) := by
  have h := d.law.probability_le_add (P := CellDemand d plan en q a z flag)
    (Q := Order.Synthesis.demand d plan en q (instrument actual) a z)
    (Bad := fun _ => False) (by
      rintro _ _ _ ⟨u,hu,same,hit,seed,tapes⟩
      exact ⟨u,hu,⟨same,need_sub hit⟩,seed,tapes⟩)
  rwa [d.law.probability_false,Rat.add_zero] at h

/-- The player is fixed for the whole cell. The permutation can still be
chosen separately at each seed, as in the original coupling. -/
@[expose] public def CellEarned (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (p : Oracle.Player) (order : Bytes → Reindex plan.slots en.signWidth)
    (u : Ω) : Prop :=
  WithTape d plan p u ((order (en.seed u)).apply (signingTapes d plan u))

public theorem cell_earned_le (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (p : Oracle.Player) (ok : Oracle.Eligible (q.limits d.limits.rounds) p)
    (order : Bytes → Reindex plan.slots en.signWidth) :
    d.law.probability (CellEarned d plan en p order) ≤ ε :=
  earned_le env game ⟨fun _ => p,fun _ => ok,fun _ => order⟩

/-- Compare misses to surplus wins on the seed-and-signing-tape law.
This permits unsuccessful evaluations on some actually required pairs. -/
@[expose] public def Available (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (flag : Bool) : Prop :=
  ∃ (p : Oracle.Player) (order : Bytes → Reindex plan.slots en.signWidth),
    Oracle.Eligible (q.limits d.limits.rounds) p ∧
    Balanced d.law (CellDemand d plan en q a z flag) (CellEarned d plan en p order)

public theorem available_le (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (available : Available d plan en q a z flag) :
    d.law.probability (CellDemand d plan en q a z flag) ≤ ε := by
  obtain ⟨p,order,ok,balance⟩ := available
  exact Rat.le_trans (compare _ _ _ balance) (cell_earned_le env game p ok order)

public theorem need_of_available (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (available : ∀ z, Available d plan en q a z flag) :
    d.law.probability (Need d q a flag) ≤ ε :=
  cell_average env.coins (fun z => available_le env game (available z))

public theorem branch_demand_le (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (branch : Order.Registers.Branch d plan q a z flag) :
    d.law.probability (CellDemand d plan en q a z flag) ≤ ε := by
  obtain ⟨p,ok,works⟩ := Order.Registers.branch_player env.cost branch
  have sub := d.law.probability_le_add (P := CellDemand d plan en q a z flag)
    (Q := Wins d plan p) (Bad := fun _ => False) (by
      rintro ω hw _ ⟨u,hu,same,hit,seed,tapes⟩
      exact (wins_fixed env.registry p hu hw (Prod.ext seed tapes)).mp (works u hu same hit))
  rw [d.law.probability_false,Rat.add_zero] at sub
  exact Rat.le_trans sub (game p ok)

end TlsAuthentication.Foundations.Signatures.Credit
