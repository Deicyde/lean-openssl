module

public import TlsAuthentication.Operational

/-!
# A structural sufficient condition at the declared numerical example

The conditions use counts, public bit dependencies and the shape of
supported rows. No security game player or bound on the probability of
a TLS event is supplied by the caller. The conditions are sufficient,
and are not asserted to hold for arbitrary deployments.
-/

namespace TlsAuthentication.Calibration
open Targets Composition Experiment Foundations Spec.TlsConn
open Targets.Recorder (instrument actual)
open Foundations.Generator (Counted)
open Foundations.Origins (SignedOmission Divergence sessionCost)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {v : VerifiedImplementation d.address} {relay a : d.Attacker}
  {T : Generator.Dictionary.Predicate}

/-- The last alternative permits many service inputs and full nonces.
Any one of the twenty positions can be chosen for each network program. -/
@[expose] public def Limited (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (a : d.Attacker) (T : Generator.Dictionary.Predicate) : Prop :=
  let P := Generator.Dictionary.Hit d resources a T
  let N := ServiceMass.width plan en
  (ServiceMass.tapes d plan P).length ≤ 2^(8*N-64) ∨
  (ServiceMass.rows d plan en P).length ≤ 2^(8*N+64) ∨
  ∃ width, (∀ u, d.law.support u → (Generator.Probe.aux d plan en u).length = width) ∧
    ∃ start, start + 13 ≤ 32 ∧
      (Generator.Window.observed d resources a T start 13).length ≤ 2^40

/-- Conditions for a single attacker. Large authority cells can use
different wire selections for different bytes. Large signing cells need
only separate the supported final actions by a single input bit. -/
public structure Local (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (a : d.Attacker) : Prop where
  authority : ∀ z i, i < 16384 → 2^64 < Authority.edgeCount d plan en resources a z i →
    Authority.Columns.Feasible d plan en resources a z i
  signature : ∀ z, 2^64 < (Signatures.rows d plan (instrument actual) resources a z).length →
    ∃ i, i < resources.endpoint ∧ Signatures.Order.Switch.Decides d plan resources a z i
  transcript : Limited d plan en a SignedOmission
  session : Limited d plan en a Divergence

private theorem session_slack (slots tests : Nat) :
    errors.generator + 2 * errors.hash ≤ sessionCost errors slots resources.shares tests := by
  unfold sessionCost
  have first {u b : Rat} (pos : 0 ≤ b) : u ≤ u + b := by
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := u)).mpr pos
  exact first (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
    (Rat.add_nonneg (by decide +kernel)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by decide +kernel))))

public theorem limited_session (env : Conditional.Environment d plan en resources)
    (lim : Limited d plan en a Divergence) : ¬ ServiceMass.Excess d plan en resources errors a := by
  intro h
  obtain ⟨one,two⟩ := h.calibrated env
  rcases lim with small | small | ⟨width,layout,start,inside,few⟩
  · exact Nat.not_le.mpr one small
  · exact Nat.not_le.mpr two small
  have outside : ¬ Counted d plan en resources errors (instrument actual) a Divergence
      (errors.generator + 2 * errors.hash) := by
    intro direct
    apply h.outsideDetector
    rcases direct with ⟨w,xs,l,fit,lens,pay,cover⟩ | ⟨_,code⟩
    · exact .inl ⟨w,xs,l,fit,lens,Rat.le_trans pay (session_slack _ _),cover⟩
    · exact .inr ⟨session_slack _ _,code⟩
  exact Nat.not_le.mpr (Generator.Window.many env layout outside inside) few

public theorem limited_transcript (env : Conditional.Environment d plan en resources)
    (lim : Limited d plan en a SignedOmission) :
    ¬ Origins.TranscriptReplay.Excess d plan en resources errors a := by
  intro h
  obtain ⟨one,two,three⟩ := h.calibrated env
  rcases lim with small | small | ⟨width,layout,start,inside,few⟩
  · exact Nat.not_le.mpr one small
  · exact Nat.not_le.mpr two small
  · exact Nat.not_le.mpr (three width layout start inside) few

public theorem Local.excludes (ok : Local d plan en a)
    (env : Conditional.Environment d plan en resources) :
    ¬ Conditional.Exception d plan en resources errors a := by
  rintro (⟨z,i,ca⟩ | ⟨_,z,sig⟩ | tr | se)
  · apply (ca.cost env).2.1
    apply ok.authority z i ca.index
    apply Nat.lt_of_not_ge
    intro few
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
      (by decide +kernel : 0 ≤ keyMassLimit)
    exact Rat.not_lt.mpr (Rat.le_trans le (by decide +kernel :
      ((2^64 : Nat) : Rat) * keyMassLimit ≤ errors.authority)) ca.rows
  · obtain ⟨i,hi,dec⟩ := ok.signature z sig.calibrated_rows
    exact Signatures.Order.Switch.excess_requires_more env sig hi dec
  · exact limited_transcript env ok.transcript tr
  · exact limited_session env ok.session se

private theorem signing (env : Conditional.Environment d plan en resources)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (resources.limits d.limits.rounds) errors.signature)
    (cells : ∀ a, Local d plan en a) :
    ∀ a, d.law.probability (Signatures.Required d (instrument actual) resources a) ≤
      errors.signature :=
  (Conditional.required_or_exception (e := errors) env game).resolve_right
    (fun ⟨a,x⟩ => (cells a).excludes env (.inr (.inl x)))

/-- All six original fields, with their original game and recorder quantifiers. -/
public theorem remaining_of_local (v : VerifiedImplementation d.address)
    (cells : ∀ a, Local d plan en a) : Conditional.Remaining d plan en v resources errors := by
  refine ⟨Conditional.origins d plan,Conditional.recording d,?_,?_,?_,?_⟩
  · intro env ca fees r hr
    exact (Authority.Exact.authorization_or_excess env ca fees v hr).resolve_right
      (fun ⟨a,z,i,x⟩ => (cells a).excludes env (.inl ⟨z,i,x⟩))
  · intro env sig r hr
    exact Signatures.transfer secret_agreement env.clock env.framing hr
      (Conditional.signature_of_required (e := errors) (plan := plan) v (signing env sig cells))
  · intro env _ gen sig hash r hr pki
    have old := (Origins.TranscriptReplay.omission_or_excess (e := errors) env gen hash).resolve_right
      (fun ⟨a,x⟩ => limited_transcript env (cells a).transcript x)
    exact Conditional.transcript_of_required env pki hr (signing env sig cells) old
  · intro env fees gen hash exchange schedule finished record r hr
    exact (ServiceMass.session_or_excess env fees gen hash exchange schedule finished record v hr).resolve_right
      (fun ⟨a,x⟩ => limited_session env (cells a).session x)

public theorem assurance_of_local (h : Conditional.Instance d plan en v resources errors relay)
    (cells : ∀ a, Local d plan en a) :
    ∃ r : Recorder, Assurance d v r relay (budget d v plan resources errors) :=
  Conditional.full_from_six (remaining_of_local v cells) h

end TlsAuthentication.Calibration
