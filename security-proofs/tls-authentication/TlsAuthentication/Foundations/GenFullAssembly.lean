module

public import TlsAuthentication.Foundations.GenFullAgreement
public import TlsAuthentication.Foundations.GenHashAssembly

/-!
# Composition with one post-setup host row

The session reduction here uses the bounded request count from the
ClientHello encoding. The resource vector and the setup fee remain
unrestricted. All construction and realization premises are explicit.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn
open Foundations.Generator.Machine (OmissionRead FullRead omission_read session_all_draws)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}

public theorem remaining_of_full_reads (env : Environment d plan en q)
    (ca : Authority.Machine.Readers env)
    (counts : SigningCounts d plan en q)
    (digest : ∀ a, OmissionRead env a)
    (channel : ∀ a, FullRead env a e) :
    Remaining d plan en v q e := by
  obtain ⟨p,ok,ordinary,other⟩ := counts
  refine ⟨origins d plan,recording d,?_,?_,?_,?_⟩
  · intro _ game errors _ hr
    exact Authority.Machine.authorization_readers env errors game v hr ca
  · intro _ game _ hr
    exact Signatures.TapeCount.signature env game v hr ⟨p,ok,ordinary⟩
  · intro _ _ gen game hash _ hr pki
    exact Signatures.Credit.transcript env pki hr
      (Signatures.TapeCount.need_le env game ⟨p,ok,other⟩)
      (omission_read env gen hash digest)
  · intro _ errors gen hash exchange schedule finished record _ hr
    exact session_all_draws env errors gen hash exchange schedule finished record v hr channel

/-- The same implementation premise and threshold as the original goal. -/
public theorem risk_of_full_reads (env : Environment d plan en q)
    (games : Primitives d plan en q e) (small : (budget d v plan q e).total ≤ maxRisk)
    (ca : Authority.Machine.Readers env) (counts : SigningCounts d plan en q)
    (digest : ∀ a, OmissionRead env a) (channel : ∀ a, FullRead env a e) :
    ∃ r : Recorder, Security d v r (budget d v plan q e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk :=
  risk_from_six (remaining_of_full_reads env ca counts digest channel) env games small

public theorem complete_of_full_reads (witness : Realizable d plan en v)
    (build : ∀ q e relay, ∀ h : Instance d plan en v q e relay,
      Authority.Machine.Readers h.environment ∧ SigningCounts d plan en q ∧
      (∀ a, OmissionRead h.environment a) ∧ (∀ a, FullRead h.environment a e)) :
    Complete d plan en v := by
  refine ⟨witness,?_⟩
  intro q e relay h
  obtain ⟨ca,counts,digest,channel⟩ := build q e relay h
  exact full_from_six (remaining_of_full_reads h.environment ca counts digest channel) h

end TlsAuthentication.Conditional
