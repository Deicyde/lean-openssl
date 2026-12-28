module

public import TlsAuthentication.ReplayBounds
public import TlsAuthentication.Foundations.AuthoritySubsetWires
public import TlsAuthentication.Foundations.SignatureTrace
public import TlsAuthentication.Foundations.SelectiveSession

/-!
# Composition with selective program construction

These are sufficient conditions for the original security and assurance
conclusions. All resource and probability parameters remain fixed. The
older replay construction still suffices. Neither construction is asserted
to exist for every deployment.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

@[expose] public def AuthorityWork (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) : Prop :=
  Authority.Residual d plan en q e.authority ∨
    ∀ a z, ∃ indices : List Nat, (∀ i ∈ indices, i < q.endpoint) ∧
      Authority.Lookup.projectBudget q.endpoint indices.length 16384 (2^indices.length) + 54 ≤
        q.work ∧
      ∃ (n : Nat) (other : List Circuit.Bits),
        (n : Rat) * e.authority + (other.length : Rat) * keyMassLimit ≤ e.issuance ∧
        Authority.PartialLists d plan en q a z indices n other

public theorem authorization_of_work (env : Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (errors : e.Nonnegative) (work : AuthorityWork d plan en q e)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  rcases work with residual | lists
  · exact Authority.authorization_of_residual env ca errors residual v r hr
  · exact Authority.authorization_of_mixed_lists env ca lists v r hr

/-- Only the constructions still needed after applying the automatic
cases. The four fields contain neither a probability bound on TLS failure
nor a predicate asserting that the server matched. -/
public structure Programs (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) : Prop where
  authority : AuthorityWork d plan en q e
  signature : Signatures.Residual d plan en q (Recorder.instrument Recorder.actual) e.signature
  transcript : Origins.OmissionPrograms d plan en q e.hash
  session : Origins.SessionRest d plan en q (Recorder.instrument Recorder.actual) e

public theorem programs_of_replays (env : Environment d plan en q) (old : Replays d plan en q) :
    Programs d plan en q e :=
  ⟨.inl (Authority.residual_of_body old.body _),Signatures.residual_of_sampled old.signatures,
    Origins.programs_of_circuits env old.omission,fun _ a _ => old.sessions a⟩

public theorem security_of_programs (env : Environment d plan en q)
    (games : Primitives d plan en q e) (work : Programs d plan en q e)
    (v : VerifiedImplementation d.address) :
    Security d v (Recorder.instrument Recorder.actual) (budget d v plan q e) := by
  have recOK := Recorder.actual_recording d env.clock env.framing
  have pki := authorization_of_work env games.ca games.errors work.authority v _ recOK
  have sig := Signatures.signature_of_residual env games.signature work.signature v
  have binding := Origins.transcript_of_programs env games.generator games.signature games.hash
    work.signature work.transcript v recOK pki
  have sessions := Origins.session_of_rest env work.session games.generator games.hash
    games.exchange games.schedule games.finished games.record v
  exact compose env.registry env.clock env.capacity games.errors
    (Environment.model d plan env) recOK ⟨binding,pki,sig,sessions⟩

variable {v : VerifiedImplementation d.address} {relay : d.Attacker}

public theorem assurance_of_programs (h : Instance d plan en v q e relay)
    (work : Programs d plan en q e) :
    Assurance d v (Recorder.instrument Recorder.actual) relay (budget d v plan q e) :=
  assure (security_of_programs h.environment h.primitives work v) h.small h.delivery

/-- The original target includes a witness and an assurance theorem for
every qualifying resource, advantage and relay choice. A builder can
use all the original instance data, including the calibration inequality. -/
public theorem complete_of_programs (witness : Realizable d plan en v)
    (build : ∀ q e relay, Instance d plan en v q e relay → Programs d plan en q e) :
    Complete d plan en v :=
  ⟨witness,fun q e relay h => ⟨_,assurance_of_programs h (build q e relay h)⟩⟩

end TlsAuthentication.Conditional
