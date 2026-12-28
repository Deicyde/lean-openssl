module

public import TlsAuthentication.Foundations.SignExactLiteral
public import TlsAuthentication.Foundations.SignatureResidual

/-!
# The precise mass relevant to one fixed signature simulation

For each value of the independent advice, project the required runs onto
the actual pair of enrollment seed and signing blocks. This counts the
mass of the supported pairs, without replacing it by a count of encoded
public inputs. The projection remains sound for every permitted reindexing.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Synthesis
open Targets Targets.Recorder Composition Experiment Circuit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d} {ε : Rat}
  {r : Recorder}

@[expose] public def demand (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) (a : d.Attacker) (z : Advice d)
    (ω : Ω) : Prop :=
  ∃ u, d.law.support u ∧ Cell d plan r q a z u ∧ en.seed u = en.seed ω ∧
    signingTapes d plan u = signingTapes d plan ω

public theorem demand_mass (env : Conditional.Environment d plan en q) (r : Recorder)
    (a : d.Attacker) (z : Advice d) :
    d.law.probability (demand d plan en q r a z) ≤
      ((Signatures.rows d plan r q a z).length : Rat) * keyMassLimit := by
  have sub := d.law.probability_le_add
    (P := demand d plan en q r a z)
    (Q := fun ω => initialBits (d.publicInput ω) ∈ Signatures.rows d plan r q a z)
    (Bad := fun _ => False) (by
      rintro ω hw _ ⟨u,hu,hit,seed,_⟩
      rw [← (env.registry.agree hu hw seed).1]
      exact cell_mem hu hit)
  rw [d.law.probability_false,Rat.add_zero] at sub
  exact Rat.le_trans sub (inputs_mass env.registry env.enrollment _)

public theorem demand_of_cover (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (cover : Covers d plan en q r a z) :
    d.law.probability (demand d plan en q r a z) ≤ ε := by
  obtain ⟨order,p,ok,win⟩ := cover
  let Q := fun (_ : Advice d) seed xs =>
    ∃ u, d.law.support u ∧ en.seed u = seed ∧ WithTape d plan p u xs
  have paid : d.law.probability (fun ω =>
      Q (advice d plan ω) (en.seed ω) (signingTapes d plan ω)) ≤ ε := by
    have sub := d.law.probability_le_add
      (P := fun ω => Q (advice d plan ω) (en.seed ω) (signingTapes d plan ω))
      (Q := Wins d plan p) (Bad := fun _ => False) (by
        rintro ω hw _ ⟨u,hu,seed,success⟩
        exact (original_tape p ω).mp ((with_tape_eq env.registry p _ hu hw seed).mp success))
    rw [d.law.probability_false,Rat.add_zero] at sub
    exact Rat.le_trans sub (game p ok)
  rw [← reorder env.coins (fun _ => order) Q] at paid
  have sub := d.law.probability_le_add
    (P := demand d plan en q r a z)
    (Q := fun ω => Q (advice d plan ω) (en.seed ω)
      ((order (en.seed ω)).apply (signingTapes d plan ω))) (Bad := fun _ => False) (by
        rintro ω _ _ ⟨u,hu,hit,seed,tapes⟩
        refine ⟨u,hu,seed,?_⟩
        rw [← seed,← tapes]
        exact win u hu hit)
  rw [d.law.probability_false,Rat.add_zero] at sub
  exact Rat.le_trans sub paid

public theorem average (coins : IndependentCoins d plan en)
    (each : ∀ z, d.law.probability (demand d plan en q r a z) ≤ ε) :
    d.law.probability (Required d r q a) ≤ ε := by
  refine d.law.selection_bound_of_joint (advice d plan)
    (fun ω => (en.seed ω,signingTapes d plan ω)) _
    (demand d plan en q r a) ε
    (fun ω hw hit => ⟨ω,hw,⟨rfl,hit⟩,rfl,rfl⟩) each coins.sign_grid ?_
  intro z u v _ _ eq
  obtain ⟨seed,tapes⟩ := Prod.mk.inj eq
  unfold demand
  rw [seed,tapes]

/-- Exact support bound for all three existing ways to cover a cell. -/
public theorem paid_or_large (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (a : d.Attacker) (z : Advice d) :
    d.law.probability (demand d plan en q (instrument actual) a z) ≤ ε ∨
    (ε < d.law.probability (demand d plan en q (instrument actual) a z) ∧
      ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit ∧
      q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length ∧
      q.work < work d plan q a z ∧
      ¬ ConstantAt d plan q a z a.val.length ∧
      ¬ Compiled d plan q a z ∧ ¬ Covers d plan en q (instrument actual) a z) := by
  by_cases small : d.law.probability (demand d plan en q (instrument actual) a z) ≤ ε
  · exact .inl small
  have no : ¬ Covers d plan en q (instrument actual) a z :=
    fun h => small (demand_of_cover env game h)
  refine .inr ⟨Rat.not_le.mp small,Rat.not_le.mp (fun low => small (Rat.le_trans
    (demand_mass env _ _ _) low)),Nat.lt_of_not_ge ?_,Nat.lt_of_not_ge ?_,
    fun fixed => no (literal_covers env fixed),fun op => no (op.actual_covers env),no⟩
  · exact fun fits => no (covers_same (sparse_cell env _ _ _ fits))
  exact fun fits => no (covers env fits)

end TlsAuthentication.Foundations.Signatures.Order.Synthesis
