module

public import TlsAuthentication.Foundations.ServiceMassCalibration
public import TlsAuthentication.Foundations.ShareCasesSwitch
import all TlsAuthentication.Foundations.OriginsRandom
import all TlsAuthentication.Foundations.OriginsSession

/-!
# Necessary support of an outstanding session violation

Work on the actual recorder and remove overruns before counting. The
same attacker must lie outside the two direct detector families and
both channel reductions. A different count on each attacker's full law
would not imply these conditions on the exceptional event itself.
-/

namespace TlsAuthentication.Foundations.ServiceMass
open Targets Targets.Recorder Composition Spec.TlsConn Generator Origins

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {r : Recorder} {a : d.Attacker}

@[expose] public def Required (d : Deployment Ω S) (q : Resources) (a : d.Attacker)
    (ω : Ω) : Prop :=
  ¬ Meter.Overrun d q.draws a ω ∧ d.game.AtFlight (instrument actual) a Divergence ω

public structure Excess (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) : Prop where
  positive : 0 < plan.slots
  small : sessionCost e plan.slots q.shares (attempts d.limits) < 1
  violation : sessionCost e plan.slots q.shares (attempts d.limits) +
      worst d (Meter.Overrun d q.draws) <
    d.law.probability (d.game.AtFlight (instrument actual) a Divergence)
  underMeter : sessionCost e plan.slots q.shares (attempts d.limits) <
    d.law.probability (Required d q a)
  outsideList : ¬ WithinList d plan en q (instrument actual) e a
  outsideDetector : ¬ Counted d plan en q e (instrument actual) a Divergence
    (sessionCost e plan.slots q.shares (attempts d.limits))
  noChannel : ¬ ChannelTest d plan en q (instrument actual) a
  noSwitch : ¬ ShareCases.Switch d plan en q a

private theorem cost_nonnegative (errors : e.Nonnegative) (slots shares tests : Nat) :
    0 ≤ sessionCost e slots shares tests := by
  obtain ⟨gen,_,_,hash,exchange,schedule,finished,record⟩ := errors
  exact Rat.add_nonneg (Rat.add_nonneg gen (Rat.mul_nonneg (by decide) hash))
    (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
      (Rat.add_nonneg (Rat.add_nonneg exchange schedule)
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
          (Rat.add_nonneg finished record))))

private theorem occupied (honest : HonestServer d.game plan)
    (pos : 0 < d.law.probability (Required d q a)) : 0 < plan.slots := by
  apply Nat.lt_of_not_ge
  intro empty
  have zero := d.law.probability_of_disjoint_support (Required d q a) (by
    rintro ω _ ⟨_,v,_,_,_,_,_,_,_,_,_,_,op,peer,c,signed,_⟩
    have lt := (issued_random honest a ω v signed.issued).1
    omega)
  rw [zero] at pos
  exact Rat.lt_irrefl pos

/-- All deployment and primitive hypotheses are the original session ones. -/
public theorem session_or_excess (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan q e) ∨ ∃ a, Excess d plan en q e a := by
  by_cases excess : ∃ a, Excess d plan en q e a
  · exact .inr excess
  left
  have full := actual_recording d env.clock env.framing
  apply (Recording.session_bound_independent env.framing full hr).mp
  apply Origins.session_bound env.server env.coins _ v q e
  intro a
  apply Classical.byContradiction
  intro failed
  have high : sessionCost e plan.slots q.shares (attempts d.limits) <
      d.law.probability (Required d q a) := by
    apply Rat.not_le.mp
    intro low
    apply failed
    refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.le_trans
      (Rat.add_le_add_right.mpr low)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
    exact fun _ _ good hit => ⟨good,hit⟩
  have pos := Rat.not_le.mp (fun h => Rat.not_le.mpr high
    (Rat.le_trans h (cost_nonnegative errors _ _ _)))
  have small := Rat.not_le.mp (fun h => Rat.not_le.mpr high
    (Rat.le_trans (d.law.probability_bounds _).2 h))
  apply excess
  refine ⟨a,occupied env.server pos,small,Rat.not_le.mp failed,high,?_,?_,?_,?_⟩
  · rintro ⟨k,width,xs,layout,work,lens,paid,hit⟩
    have first := Rat.le_trans (Generator.list_bound env.cost gen layout work lens) paid
    exact failed (Rat.le_trans (d.law.probability_le_add hit) (Rat.le_trans
      (Rat.add_le_add_right.mpr first)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a))))
  · exact fun counted => failed (session_counted env full gen hash counted)
  · exact fun circuit => failed (circuit.bound gen hash exchange schedule finished record)
  · exact fun sim => failed (sim.bound env gen hash exchange schedule finished record)

public theorem Excess.calibrated (h : Excess d plan en Calibration.resources Calibration.errors a)
    (env : Conditional.Environment d plan en Calibration.resources) :
    2 ^ (8 * width plan en - 64) < (tapes d plan (Required d Calibration.resources a)).length ∧
    2 ^ (8 * width plan en + 64) < (rows d plan en (Required d Calibration.resources a)).length := by
  have count := session env h.underMeter
  exact ⟨count.1 h.positive,count.2⟩

/-- Both cardinalities are on the very same attacker's supported,
non-overrunning divergence samples. -/
public theorem calibrated_session_or_excess (env : Conditional.Environment d plan en Calibration.resources)
    (gen : GeneratorSecurity d plan en Calibration.resources.generator Calibration.errors.generator)
    (hash : TranscriptHashSecurity (Calibration.resources.limits 1) Calibration.errors.hash)
    (exchange : KeyExchangeSecurity (Calibration.resources.limits 0) Calibration.errors.exchange)
    (schedule : KeyScheduleSecurity (Calibration.resources.limits 16) Calibration.errors.schedule)
    (finished : FinishedSecurity (Calibration.resources.limits 1) Calibration.errors.finished)
    (record : RecordSecurity Calibration.resources.records Calibration.errors.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan Calibration.resources Calibration.errors) ∨
    ∃ a, Excess d plan en Calibration.resources Calibration.errors a ∧
      2 ^ (8 * width plan en - 64) < (tapes d plan (Required d Calibration.resources a)).length ∧
      2 ^ (8 * width plan en + 64) < (rows d plan en (Required d Calibration.resources a)).length := by
  rcases session_or_excess env Calibration.feasible_arithmetic.1 gen hash exchange schedule
      finished record v hr with done | ⟨a,h⟩
  · exact .inl done
  · exact .inr ⟨a,h,h.calibrated env⟩

end TlsAuthentication.Foundations.ServiceMass
