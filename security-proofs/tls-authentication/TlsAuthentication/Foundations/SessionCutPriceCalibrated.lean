module

public import TlsAuthentication.Foundations.SessionCutPrice
import all TlsAuthentication.Foundations.Channel

/-!
# Quantitative exclusions for the same over-budget cut and component

The slot and group may be chosen after finding the expensive component.
For each choice the fixed outside data can differ. Only supported runs of
the indicated event count toward the lower bounds.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Spec.TlsConn Spec.Tlsext Channel ShareExact

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {r : Recorder} {a : d.Attacker} {P : Ω → Prop} {price : Rat}

private theorem first {a b : Rat} (pos : 0 ≤ b) : a ≤ a + b := by
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := a)).mpr pos

public theorem fee_minimum {slots : Nat} (pos : 0 < slots) (tests : Nat) (j : Kind) :
    Calibration.errors.generator + 2 * Calibration.errors.hash ≤
      fee Calibration.errors slots Calibration.resources.shares tests j := by
  have count : (12 : Rat) * ((1 : Nat) : Rat) * (Calibration.resources.shares + 1 : Nat) ≤
      12 * (slots : Rat) * (Calibration.resources.shares + 1 : Nat) :=
    Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr pos) (by decide))
      Rat.natCast_nonneg
  have scaled := Rat.mul_le_mul_of_nonneg_right count
    (by decide +kernel : 0 ≤ Calibration.errors.exchange)
  cases j
  · exact Rat.le_refl
  · exact Rat.le_trans (by decide +kernel) scaled
  · exact Rat.le_trans (Rat.le_trans (by decide +kernel) scaled)
      (Rat.mul_le_mul_of_nonneg_left
        (first (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
          (by decide +kernel)))
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg))

public theorem cost_minimum (slots tests : Nat) :
    Calibration.errors.generator + 2 * Calibration.errors.hash ≤
      sessionCost Calibration.errors slots Calibration.resources.shares tests := by
  unfold sessionCost
  exact first (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
    (Rat.add_nonneg (by decide +kernel)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by decide +kernel))))

public structure Calibrated (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (a : d.Attacker) (P : Ω → Prop) : Prop where
  noDetector : ¬ Detected d plan en Calibration.resources Calibration.errors a P
  tapes : 2 ^ (8 * ServiceMass.width plan en - 64) < (ServiceMass.tapes d plan P).length
  pairs : 2 ^ (8 * ServiceMass.width plan en + 64) < (ServiceMass.rows d plan en P).length
  everySlot : ∀ {i}, i < plan.slots → ∀ group : NamedGroup,
    ∃ z, 2 ^ (8 * serverWidth group - 64) <
      (ServiceMass.hits d.law (serverCoins d i group)
        (fun x => P x ∧ serviceOutside d plan en i group x = z)).length

public theorem Expensive.calibrated
    (h : Expensive d plan en Calibration.resources Calibration.errors a P price)
    (env : Conditional.Environment d plan en Calibration.resources) (positive : 0 < plan.slots)
    (minimum : Calibration.errors.generator + 2 * Calibration.errors.hash ≤ price) :
    Calibrated d plan en a P := by
  have ge : Calibration.errors.generator ≤ price := Rat.le_trans (by decide +kernel) minimum
  have strict : Calibration.errors.generator < d.law.probability P :=
    Rat.not_le.mp (fun rev => Rat.not_le.mpr h.high (Rat.le_trans rev ge))
  exact ⟨h.outsideDetector minimum, ServiceMass.calibrated_tapes env.coins positive strict,
    ServiceMass.calibrated_rows env.coins env.registry env.enrollment strict,
    fun {_} hi g => slot_variation env.coins strict hi g⟩

public theorem calibrated_session_or_excess
    (env : Conditional.Environment d plan en Calibration.resources)
    (gen : GeneratorSecurity d plan en Calibration.resources.generator Calibration.errors.generator)
    (hash : TranscriptHashSecurity (Calibration.resources.limits 1) Calibration.errors.hash)
    (exchange : KeyExchangeSecurity (Calibration.resources.limits 0) Calibration.errors.exchange)
    (schedule : KeyScheduleSecurity (Calibration.resources.limits 16) Calibration.errors.schedule)
    (finished : FinishedSecurity (Calibration.resources.limits 1) Calibration.errors.finished)
    (record : RecordSecurity Calibration.resources.records Calibration.errors.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan Calibration.resources Calibration.errors) ∨
    ∃ a, ServiceMass.Excess d plan en Calibration.resources Calibration.errors a ∧
      Expensive d plan en Calibration.resources Calibration.errors a
        (Under d plan Calibration.resources a)
        (sessionCost Calibration.errors plan.slots Calibration.resources.shares (attempts d.limits)) ∧
      Calibrated d plan en a (Under d plan Calibration.resources a) ∧
      ∃ j, Expensive d plan en Calibration.resources Calibration.errors a
        (Piece d plan Calibration.resources a j)
        (fee Calibration.errors plan.slots Calibration.resources.shares (attempts d.limits) j) ∧
        Calibrated d plan en a (Piece d plan Calibration.resources a j) := by
  rcases session_or_excess env Calibration.feasible_arithmetic.1 gen hash exchange schedule
      finished record v hr with done | ⟨a,old,cut,j,piece⟩
  · exact .inl done
  · exact .inr ⟨a,old,cut,cut.calibrated env old.positive (cost_minimum _ _),j,piece,
      piece.calibrated env old.positive (fee_minimum old.positive _ j)⟩

end TlsAuthentication.Foundations.Origins.SessionCut
