module

public import TlsAuthentication.Foundations.SignatureOrder
public import TlsAuthentication.Foundations.SignOrder
public import TlsAuthentication.Foundations.OmissionReduction

/-!
# The selective, order-aware signature reduction

Averaging over a fixed independent tape costs no extra factor. The
allowed reindexing is a proof coupling of the challenger's existing
uniform coins. The public wires, permitted oracle moves and budgets
are the original ones.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment
open Spec.TlsConn (VerifiedImplementation)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {r : Recorder} {ε : Rat} {e : Advantages}

private theorem paid (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (rest : Residual d plan en q r ε) (pos : 0 < ε) (small : ε < 1) (a : d.Attacker) :
    d.law.probability (Required d r q a) ≤ ε := by
  let chooseCell := fixed_cell env game rest pos small a
  let order := fun z => Classical.choose (chooseCell z)
  let Q := fun z => Classical.choose (Classical.choose_spec (chooseCell z))
  have ok (z : Advice d) := Classical.choose_spec (Classical.choose_spec (chooseCell z))
  have avg : d.law.probability
      (fun ω => Q (advice d plan ω) (en.seed ω) (signingTapes d plan ω)) ≤ ε := by
    refine d.law.selection_bound_of_joint (advice d plan)
      (fun ω => (en.seed ω,signingTapes d plan ω)) _
      (fun z ω => Q z (en.seed ω) (signingTapes d plan ω)) ε
      (fun _ _ h => h) (fun z => (ok z).2) env.coins.sign_grid ?_
    intro z u v _ _ eq
    obtain ⟨s,t⟩ := Prod.mk.inj eq
    rw [s,t]
  rw [← reorder env.coins order Q] at avg
  refine Rat.le_trans ?_ avg
  have sub := d.law.probability_le_add (P := Required d r q a)
    (Q := fun ω => Q (advice d plan ω) (en.seed ω)
      ((order (advice d plan ω) (en.seed ω)).apply (signingTapes d plan ω)))
    (Bad := fun _ => False) (fun ω hw _ h => (ok _).1 ω hw ⟨rfl,h⟩)
  rw [d.law.probability_false,Rat.add_zero] at sub
  exact sub

public theorem required_bound (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (rest : Residual d plan en q r ε) (a : d.Attacker) :
    d.law.probability (Required d r q a) ≤ ε := by
  by_cases large : 1 ≤ ε
  · exact Rat.le_trans (d.law.probability_bounds _).2 large
  by_cases zero : ε = 0
  · subst ε
    refine Rat.le_trans ?_ (zero_new env game r a)
    have sub := d.law.probability_le_add (P := Required d r q a)
      (Q := d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w))
      (Bad := fun _ => False) (fun _ _ _ h => h.2)
    rw [d.law.probability_false,Rat.add_zero] at sub
    exact sub
  have pos := Rat.lt_iff_le_and_ne.mpr ⟨game_nonnegative env game,Ne.symm zero⟩
  exact paid env game rest pos (Rat.not_le.mp large) a

public theorem new_or_meter (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (rest : Residual d plan en q r ε) (a : d.Attacker) :
    d.law.probability (fun ω => Meter.Overrun d q.draws a ω ∨
      d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω) ≤
      ε + worst d (Meter.Overrun d q.draws) := by
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr (required_bound env game rest a))
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  exact fun _ _ within event => ⟨within,event.resolve_left within⟩

public theorem signature_of_residual (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (rest : Residual d plan en q r e.signature) (v : VerifiedImplementation d.address) :
    d.game.SignatureBound r (budget d v plan q e) := by
  intro a
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr (required_bound env game rest a))
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  rintro _ _ within ⟨x,done,yes,fresh,last,t,b,w,cap,_,grant,new⟩
  exact ⟨within,x,done,yes,fresh,last,t,b,w,cap,grant,new⟩

/-- In the numerical example, each required row contributes at most
2^-128 of the independent enrollment mass. This sufficient count is
per program and advice, with no sum over advice values. -/
public theorem calibrated_count (env : Conditional.Environment d plan en Calibration.resources)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (Calibration.resources.limits d.limits.rounds) Calibration.errors.signature)
    (few : ∀ a z, (rows d plan r Calibration.resources a z).length ≤ 2^64)
    (v : VerifiedImplementation d.address) :
    d.game.SignatureBound r (budget d v plan Calibration.resources Calibration.errors) := by
  refine signature_of_residual env game ?_ v
  intro _ _ a z _ large
  have upper := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (few a z))
    (by decide +kernel : 0 ≤ keyMassLimit)
  exact (Rat.not_lt.mpr (Rat.le_trans upper
    (by decide +kernel : ((2^64 : Nat) : Rat) * keyMassLimit ≤ Calibration.errors.signature)) large).elim

public theorem transcript_of_residual (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (sig : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (rest : Residual d plan en q r e.signature)
    (old : Origins.OmissionCircuits d plan en q r)
    (v : VerifiedImplementation d.address)
    (pki : d.game.AuthorizationBound r (budget d v plan q e)) :
    d.game.TranscriptBound r (budget d v plan q e) :=
  Origins.transcript_of_new env.server pki (new_or_meter env sig rest)
    (Origins.omission_of_circuits (Nat.le_trans (by decide) env.cost.draws) errors old gen hash)

end TlsAuthentication.Foundations.Signatures
