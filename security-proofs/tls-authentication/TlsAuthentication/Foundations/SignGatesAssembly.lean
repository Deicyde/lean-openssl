module

public import TlsAuthentication.Foundations.GenFullAssembly
public import TlsAuthentication.Foundations.SignGatesReduction

/-! # The original composition with public components for both signing cases

The public routing, exchange and hello circuits are derived from the
environment. Computing the decision bits from those components within
the game limits remains an explicit construction problem.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn
open Foundations.Signatures.Order.Observed (QuestionsFit RoutesAtVisits routes_exist need_components)
open Foundations.Generator.Machine (OmissionRead FullRead omission_read session_all_draws)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}

@[expose] public def ServiceWiring (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) :=
  ∀ codes : Authority.Machine.Components, codes.Fits q.endpoint →
    Authority.Machine.Responds codes.exchange → RoutesAtVisits d plan codes →
    ∀ flag, QuestionsFit d plan en q e.signature flag codes

public theorem remaining_of_service_wiring (env : Environment d plan en q)
    (ca : Authority.Machine.Readers env)
    (wiring : ServiceWiring d plan en q e)
    (digest : ∀ a, OmissionRead env a)
    (channel : ∀ a, FullRead env a e) :
    Remaining d plan en v q e := by
  obtain ⟨codes,ok,ex,routes⟩ := routes_exist env
  have compute := wiring codes ok ex routes
  refine ⟨origins d plan,recording d,?_,?_,?_,?_⟩
  · intro _ game errors _ hr
    exact Authority.Machine.authorization_readers env errors game v hr ca
  · intro _ game _ hr
    exact Signatures.Credit.signature env v hr
      (need_components env game ex routes (compute false))
  · intro _ _ gen game hash _ hr pki
    exact Signatures.Credit.transcript env pki hr
      (need_components env game ex routes (compute true))
      (omission_read env gen hash digest)
  · intro _ errors gen hash exchange schedule finished record _ hr
    exact session_all_draws env errors gen hash exchange schedule finished record v hr channel

/-- The same implementation premise and threshold as the original goal. -/
public theorem risk_of_service_wiring (env : Environment d plan en q)
    (games : Primitives d plan en q e) (small : (budget d v plan q e).total ≤ maxRisk)
    (ca : Authority.Machine.Readers env) (wiring : ServiceWiring d plan en q e)
    (digest : ∀ a, OmissionRead env a) (channel : ∀ a, FullRead env a e) :
    ∃ r : Recorder, Security d v r (budget d v plan q e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk :=
  risk_from_six (remaining_of_service_wiring env ca wiring digest channel) env games small

public theorem complete_of_service_wiring (witness : Realizable d plan en v)
    (build : ∀ q e relay, ∀ h : Instance d plan en v q e relay,
      Authority.Machine.Readers h.environment ∧ ServiceWiring d plan en q e ∧
      (∀ a, OmissionRead h.environment a) ∧ (∀ a, FullRead h.environment a e)) :
    Complete d plan en v := by
  refine ⟨witness,?_⟩
  intro q e relay h
  obtain ⟨ca,wiring,digest,channel⟩ := build q e relay h
  exact full_from_six (remaining_of_service_wiring h.environment ca wiring digest channel) h

end TlsAuthentication.Conditional
