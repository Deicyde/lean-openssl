module

public import TlsAuthentication.Foundations.SignBranchCellMass

/-!
# Necessary conditions for excess on one signature branch

One fixed advice value simultaneously witnesses all the conclusions.
The argument is uniform in the flag, so the ordinary and omitted
ServerHello cases can use different advice values and different players.
-/

namespace TlsAuthentication.Foundations.Signatures.Credit
open Targets Targets.Recorder Composition Experiment Circuit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat} {a : d.Attacker} {z : Advice d} {flag : Bool}

/-- A strict weighted deficit holds even when all surplus wins on
other pairs are credited to the player. -/
public structure CellExcess (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (ε : Rat) (a : d.Attacker) (z : Advice d) (flag : Bool) : Prop where
  supported : ε < d.law.probability (CellDemand d plan en q a z flag)
  sample : ∃ u, d.law.support u ∧ advice d plan u = z ∧ Need d q a flag u
  full : Order.Synthesis.Excess d plan en q ε a z
  registers : ¬ Order.Registers.Branch d plan q a z flag
  short : ∀ (p : Oracle.Player), Oracle.Eligible (q.limits d.limits.rounds) p →
    ∀ order : Bytes → Reindex plan.slots en.signWidth,
    d.law.mass (fun u => CellEarned d plan en p order u ∧ ¬ CellDemand d plan en q a z flag u) <
      d.law.mass (fun u => CellDemand d plan en q a z flag u ∧ ¬ CellEarned d plan en p order u)

private theorem one_cell (coins : IndependentCoins d plan en)
    (bad : ε < d.law.probability (Need d q a flag)) :
    ∃ z, ε < d.law.probability (CellDemand d plan en q a z flag) := by
  apply Classical.byContradiction
  intro all
  exact Rat.not_le.mpr bad (cell_average coins (fun z =>
    Rat.not_lt.mp (fun high => all ⟨z,high⟩)))

public theorem cell_of_excess (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (bad : ε < d.law.probability (Need d q a flag)) :
    ∃ z, CellExcess d plan en q ε a z flag := by
  have pos : 0 < ε := by
    apply Classical.byContradiction
    intro zero
    have upper := required_bound (r := instrument actual) env game
      (fun h => (zero h).elim) a
    have sub := d.law.probability_le_add (P := Need d q a flag)
      (Q := Required d (instrument actual) q a) (Bad := fun _ => False)
      (fun _ _ _ hit => need_sub hit)
    rw [d.law.probability_false,Rat.add_zero] at sub
    exact Rat.not_le.mpr bad (Rat.le_trans sub upper)
  have small : ε < 1 := Rat.not_le.mp (fun le =>
    Rat.not_le.mpr bad (Rat.le_trans (d.law.probability_bounds _).2 le))
  obtain ⟨z,high⟩ := one_cell env.coins bad
  have full : Order.Synthesis.Excess d plan en q ε a z := by
    rcases Order.Synthesis.paid_or_large env game a z with low |
      ⟨mass,rows,staticCost,adaptiveCost,vary,noCode,noPlayer⟩
    · exact (Rat.not_le.mpr high (Rat.le_trans (cell_sub d plan en q a z flag) low)).elim
    exact ⟨pos,small,mass,rows,staticCost,adaptiveCost,vary,noCode,noPlayer⟩
  refine ⟨z,high,?_,full,fun branch => Rat.not_le.mpr high
    (branch_demand_le env game branch),?_⟩
  · apply Classical.byContradiction
    intro no
    have nil := d.law.probability_of_disjoint_support (CellDemand d plan en q a z flag) (by
      rintro _ _ ⟨u,hu,same,hit,_⟩
      exact no ⟨u,hu,same,hit⟩)
    rw [nil] at high
    exact Rat.not_le.mpr high (Rat.le_of_lt pos)
  intro p ok order
  exact Nat.lt_of_not_ge fun balance => Rat.not_le.mpr high
    (available_le env game ⟨p,order,ok,balance⟩)

public theorem need_or_cell (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (a : d.Attacker) (flag : Bool) :
    d.law.probability (Need d q a flag) ≤ ε ∨
      ∃ z, CellExcess d plan en q ε a z flag := by
  by_cases paid : d.law.probability (Need d q a flag) ≤ ε
  · exact .inl paid
  exact .inr (cell_of_excess env game (Rat.not_le.mp paid))

/-- The deficit entails a missed original sample at that same advice
value and flag, even if signing tapes are coupled differently by seed. -/
public theorem CellExcess.missed (h : CellExcess d plan en q ε a z flag)
    (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (p : Oracle.Player) (ok : Oracle.Eligible (q.limits d.limits.rounds) p)
    (order : Bytes → Reindex plan.slots en.signWidth) :
    ∃ u, d.law.support u ∧ advice d plan u = z ∧ Need d q a flag u ∧
      ¬ CellEarned d plan en p order u := by
  apply Classical.byContradiction
  intro no
  have sub := d.law.probability_le_add (P := CellDemand d plan en q a z flag)
    (Q := CellEarned d plan en p order) (Bad := fun _ => False) (by
      rintro ω hw _ ⟨u,hu,same,hit,seed,tapes⟩
      have earned : CellEarned d plan en p order u := Classical.byContradiction
        (fun miss => no ⟨u,hu,same,hit,miss⟩)
      unfold CellEarned at earned ⊢
      rw [← seed,← tapes]
      exact (with_tape_eq env.registry p _ hu hw seed).mp earned)
  rw [d.law.probability_false,Rat.add_zero] at sub
  exact Rat.not_le.mpr h.supported (Rat.le_trans sub (cell_earned_le env game p ok order))

end TlsAuthentication.Foundations.Signatures.Credit
