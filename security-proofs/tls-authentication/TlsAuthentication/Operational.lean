module

public import TlsAuthentication.Synthesis
public import TlsAuthentication.Foundations.CaExcess
public import TlsAuthentication.Foundations.TranscriptExcess
public import TlsAuthentication.Foundations.ShareExactSchedule

/-!
# The original hypotheses imply security or a quantitative exception

All exceptions refer to events under the deployment's actual law.
This module never imports Conditional.lean. It does not assume a policy
compiler, an ideal simulation, or the existence of a deployment.
-/

namespace TlsAuthentication.Conditional
open Targets Composition Experiment Foundations Spec.TlsConn
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}
  {relay a : d.Attacker} {r : Recorder}

/-- The same attacker must have excessive mass before conditioning,
as well as a large cell even after fixing independent advice. -/
@[expose] public def SigningExcess (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) (a : d.Attacker) : Prop :=
  e.signature < d.law.probability (Signatures.Required d (instrument actual) q a) ∧
    ∃ z, Signatures.Order.Synthesis.Excess d plan en q e.signature a z

@[expose] public def Exception (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) (a : d.Attacker) : Prop :=
  (∃ z i, Authority.Exact.Excess d plan en q e a z i) ∨
  SigningExcess d plan en q e a ∨
  Origins.TranscriptReplay.Excess d plan en q e a ∨
  ServiceMass.Excess d plan en q e a

public theorem required_or_exception (env : Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) :
    (∀ a, d.law.probability (Signatures.Required d (instrument actual) q a) ≤ e.signature) ∨
      ∃ a, SigningExcess d plan en q e a := by
  by_cases too : ∃ a, SigningExcess d plan en q e a
  · exact .inr too
  left
  intro a
  apply Classical.byContradiction
  intro high
  exact too ⟨a,Rat.not_le.mp high,
    (Signatures.Order.Synthesis.required_or_excess env game a).resolve_left high⟩

public theorem signature_of_required (v : VerifiedImplementation d.address)
    (paid : ∀ a, d.law.probability (Signatures.Required d (instrument actual) q a) ≤ e.signature) :
    d.game.SignatureBound (instrument actual) (budget d v plan q e) := by
  intro a
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr (paid a))
      (Rat.add_le_add_left.mpr (le_worst d (Meter.Overrun d q.draws) a)))
  rintro _ _ within ⟨x,done,yes,fresh,last,t,b,w,cap,_,grant,new⟩
  exact ⟨within,x,done,yes,fresh,last,t,b,w,cap,grant,new⟩

public theorem transcript_of_required (env : Environment d plan en q)
    (pki : d.game.AuthorizationBound r (budget d v plan q e)) (recOK : Recording d r)
    (paid : ∀ a, d.law.probability (Signatures.Required d (instrument actual) q a) ≤ e.signature)
    (older : Origins.OmissionEstimate d (instrument actual) q e) :
    d.game.TranscriptBound r (budget d v plan q e) := by
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.transcript_bound_independent full.all recOK.all full.records recOK.records _).mp
  refine Origins.transcript_of_new env.server
    ((d.game.authorization_bound_independent recOK.all full.all _).mp pki) ?_ older
  intro a
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr (paid a))
      (Rat.add_le_add_left.mpr (le_worst d (Meter.Overrun d q.draws) a)))
  exact fun _ _ within event => ⟨within,event.resolve_left within⟩

/-- No general extractor premise. The two signature uses share one
estimate. If the reductions hold, they hold for every faithful recorder. -/
public theorem reductions_or_exception (env : Environment d plan en q)
    (games : Primitives d plan en q e) (v : VerifiedImplementation d.address) :
    (∀ r, Recording d r → Reductions d r (budget d v plan q e)) ∨
      ∃ a, Exception d plan en q e a := by
  have full := Recorder.actual_recording d env.clock env.framing
  rcases Authority.Exact.authorization_or_excess env games.ca games.errors v full with
    pki | ⟨a,z,i,bad⟩
  · rcases required_or_exception (e := e) env games.signature with paid | ⟨a,bad⟩
    · rcases Origins.TranscriptReplay.omission_or_excess (e := e) env games.generator games.hash with
        old | ⟨a,bad⟩
      · rcases ServiceMass.session_or_excess env games.errors games.generator games.hash games.exchange
          games.schedule games.finished games.record v full with session | ⟨a,bad⟩
        · have ok : Reductions d (instrument actual) (budget d v plan q e) :=
            ⟨transcript_of_required env pki full paid old,pki,
              signature_of_required (plan := plan) (e := e) v paid,session⟩
          exact .inl fun _ recOK => Recording.reductions env.framing full recOK ok
        · exact .inr ⟨a,.inr (.inr (.inr bad))⟩
      · exact .inr ⟨a,.inr (.inr (.inl bad))⟩
    · exact .inr ⟨a,.inr (.inl bad)⟩
  · exact .inr ⟨a,.inl ⟨z,i,bad⟩⟩

public theorem security_or_exception (env : Environment d plan en q)
    (games : Primitives d plan en q e) (v : VerifiedImplementation d.address) :
    (∀ r, Recording d r → Security d v r (budget d v plan q e)) ∨
      ∃ a, Exception d plan en q e a := by
  rcases reductions_or_exception env games v with ok | bad
  · have model := model_of_origins env.registry env.coins env.server (origins d plan env.server)
    exact .inl fun r hr => compose env.registry env.clock env.capacity games.errors model hr (ok r hr)
  · exact .inr bad

/-- Exactly the original assurance conclusion in the first branch. -/
public theorem assurance_or_exception (h : Instance d plan en v q e relay) :
    (∃ r : Recorder, Assurance d v r relay (budget d v plan q e)) ∨
      ∃ a, Exception d plan en q e a := by
  rcases security_or_exception h.environment h.primitives v with ok | bad
  · have recOK := Recorder.actual_recording d h.environment.clock h.environment.framing
    exact .inl ⟨_,assure (ok _ recOK) h.small h.delivery⟩
  · exact .inr bad

/-- If completion fails despite realizability, one *qualifying* resource
vector and one attacker must exhibit a quantitative exception. -/
public theorem complete_or_exception (witness : Realizable d plan en v) :
    Complete d plan en v ∨
      ∃ q e relay a, Instance d plan en v q e relay ∧ Exception d plan en q e a := by
  by_cases bad : ∃ q e relay a, Instance d plan en v q e relay ∧ Exception d plan en q e a
  · exact .inr bad
  exact .inl ⟨witness,fun q e relay h => (assurance_or_exception h).resolve_right
    (fun ⟨a,ex⟩ => bad ⟨q,e,relay,a,h,ex⟩)⟩

end TlsAuthentication.Conditional
