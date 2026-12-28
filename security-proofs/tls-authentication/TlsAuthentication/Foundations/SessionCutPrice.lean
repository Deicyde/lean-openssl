module

public import TlsAuthentication.Foundations.SessionCutPriceDictionary
import all TlsAuthentication.Foundations.SessionUnion

/-!
# The original session bound or a costly component of the record cut

Both the whole cut and the selected component are under the draw meter.
The component additionally requires actual divergence. A single attacker
witnesses all the exclusions, including the original two circuit routes.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Spec.TlsConn Spec.Tlsext Generator

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker} {r : Recorder}
  {P : Ω → Prop} {price : Rat}

@[expose] public def Detected (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) (P : Ω → Prop) : Prop :=
  ∃ c, Oracle.Eligible q.generator (detector c) ∧
    (∀ ω, d.law.support ω → ¬ Oracle.guess (Oracle.eval c (Probe.aux d plan en ω ++ [false]))) ∧
    (∀ ω, d.law.support ω → TwoSlices (q.limits 1) e.hash (reads c (Probe.aux d plan en ω))) ∧
    ∀ ω, d.law.support ω → P ω → CapturedNonce d plan en a (reads c) ω

public structure Expensive (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) (P : Ω → Prop) (price : Rat) : Prop where
  high : price < d.law.probability P
  outsideList : ¬ ListPath d plan en q a P (fun n => (n : Rat) / 256^32 + e.generator ≤ price)
  outsideDetector : e.generator + 2 * e.hash ≤ price → ¬ Detected d plan en q e a P
  tapes : price * (256 : Rat) ^ ServiceMass.width plan en < ((ServiceMass.tapes d plan P).length : Rat)
  rows : price * (256 : Rat) ^ ServiceMass.width plan en <
    ((ServiceMass.rows d plan en P).length : Rat) * keyMassLimit
  independent : ∀ {i}, i < plan.slots → ∀ (group : NamedGroup)
      (dict : ShareExact.ServiceOutside d → List Bytes),
    (∀ ω, d.law.support ω → P ω → ShareExact.serverCoins d i group ω ∈
      dict (ShareExact.serviceOutside d plan en i group ω)) →
    ∃ z, price * (256 : Rat) ^ Channel.serverWidth group < ((dict z).length : Rat)

private theorem expensive (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (within : ∀ ω, P ω → ¬ Meter.Overrun d q.draws a ω)
    (high : price < d.law.probability P) :
    Expensive d plan en q e a P price := by
  refine ⟨high,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,width,xs,layout,work,lens,paid,matchList⟩
    exact Rat.not_le.mpr high (Rat.le_trans (event_le d.law
      (fun ω hw hit => matchList ω hw (within ω hit) hit))
      (Rat.le_trans (Generator.list_bound env.cost gen layout work lens) paid))
  · rintro paid ⟨c,work,reject,slices,hit⟩
    exact Rat.not_le.mpr high (Rat.le_trans (event_le d.law hit)
      (Rat.le_trans (captured_detector env gen hash a c work reject slices) paid))
  · have h := Rat.mul_lt_mul_of_pos_right high
      (Rat.pow_pos (n := ServiceMass.width plan en) (by decide : (0:Rat) < 256))
    exact Rat.not_le.mp (fun reverse =>
      Rat.not_le.mpr h (Rat.le_trans (ServiceMass.mass env.coins P) reverse))
  · have h := Rat.mul_lt_mul_of_pos_right high
      (Rat.pow_pos (n := ServiceMass.width plan en) (by decide : (0:Rat) < 256))
    exact Rat.not_le.mp (fun reverse => Rat.not_le.mpr h (Rat.le_trans
      (ServiceMass.joint_mass env.coins env.registry env.enrollment P) reverse))
  · intro i lt g
    exact large_dictionary (ShareExact.server_split env.coins lt g) high

public theorem session_or_excess (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan q e) ∨
    ∃ a, ServiceMass.Excess d plan en q e a ∧
      Expensive d plan en q e a (Under d plan q a)
        (sessionCost e plan.slots q.shares (attempts d.limits)) ∧
      ∃ j, Expensive d plan en q e a (Piece d plan q a j)
        (fee e plan.slots q.shares (attempts d.limits) j) := by
  rcases ServiceMass.session_or_excess env errors gen hash exchange schedule finished
      record v hr with done | ⟨a,excess⟩
  · exact .inl done
  obtain ⟨j,big⟩ := high_piece env excess
  refine .inr ⟨a,excess,expensive env gen hash (fun _ h => h.1) ?_,
    j,expensive env gen hash (fun _ h => h.1.1) big⟩
  exact Rat.not_le.mp (fun h => Rat.not_le.mpr excess.underMeter (Rat.le_trans (under env a) h))

end TlsAuthentication.Foundations.Origins.SessionCut
