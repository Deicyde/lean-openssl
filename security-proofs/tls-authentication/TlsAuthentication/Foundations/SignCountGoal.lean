module

public import TlsAuthentication.Foundations.SignCountAggregate
import all TlsAuthentication.Foundations.SignCountAggregate

/-!
# Exact comparison for the original signature goal

Use the full ordinary fresh-message event on the actual recorder and
the original worst-case metering allowance. No restriction to samples
within the meter is imposed on the left-hand side.
-/

namespace TlsAuthentication.Foundations.Signatures.TapeCount
open Targets Composition
open Spec.TlsConn (VerifiedImplementation)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {r : Recorder}

/-- At any given primitive bound, a single fixed player's win count
plus the original overrun allowance suffices for the signature goal. -/
public theorem signature (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (counts : ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ a,
      d.law.probability (Credit.FreshMessage d a false) * scale plan en ≤
        (winCount d plan en p : Rat) + worst d (Meter.Overrun d q.draws) * scale plan en) :
    d.game.SignatureBound r (budget d v plan q e) := by
  obtain ⟨p,ok,all⟩ := counts
  apply Signatures.transfer secret_agreement env.clock env.framing hr
  intro a
  rw [Credit.binding_event]
  change d.law.probability (Credit.FreshMessage d a false) ≤
    e.signature + worst d (Meter.Overrun d q.draws)
  refine Rat.le_trans ?_ (Rat.add_le_add_right.mpr (game p ok))
  change _ ≤ d.law.probability (Wins d plan p) + _
  apply unscale_le (scale_pos plan en)
  rw [Rat.add_mul,wins_scaled env.registry env.coins]
  exact all a

/-- Uniformly over the primitive bound, the comparison is also necessary.
Choose the tightest attainable signing error and transfer the given
recorder's bound back to the actual recorder. The other advantage fields
do not enter the signature component of the original budget. -/
public theorem goal_iff (env : Conditional.Environment d plan en q)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    (∀ e : Advantages, SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature →
      d.game.SignatureBound r (budget d v plan q e)) ↔
    ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ a,
      d.law.probability (Credit.FreshMessage d a false) * scale plan en ≤
        (winCount d plan en p : Rat) + worst d (Meter.Overrun d q.draws) * scale plan en := by
  refine ⟨?_,fun counts _ game => signature env game v hr counts⟩
  intro h
  obtain ⟨p,ok,tight⟩ := maximizer env
  let e : Advantages := ⟨0,0,d.law.probability (Wins d plan p),0,0,0,0,0⟩
  have actual := (Signatures.bound_independent secret_agreement env.framing hr
    (Recorder.actual_recording d env.clock env.framing)).mp (h e tight)
  refine ⟨p,ok,?_⟩
  intro a
  have le := actual a
  rw [Credit.binding_event] at le
  change d.law.probability (Credit.FreshMessage d a false) ≤
    d.law.probability (Wins d plan p) + worst d (Meter.Overrun d q.draws) at le
  rw [← wins_scaled env.registry env.coins,← Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (scale_pos plan en))

end TlsAuthentication.Foundations.Signatures.TapeCount
