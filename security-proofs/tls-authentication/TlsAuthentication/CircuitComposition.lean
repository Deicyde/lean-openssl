module

public import TlsAuthentication.Selective
public import TlsAuthentication.Foundations.CompiledPolicy

/-!
# Applying the checked circuit reductions to the original completion target

The chooser of a circuit can depend on the fixed eligible attacker and
independent advice. None of the four constructions receives the unknown
sample as an input when choosing the circuit. Every use of the eight
games is on their original law and at the original price.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}

/-- These are sufficient construction goals. The first two ask only for
implementations of the fixed semantic functions on the remaining inputs.
The last two allow any game programs satisfying the indicated simulations. -/
public structure CircuitObligations (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) : Prop where
  authority : 0 < e.authority → 16384 * e.authority < 1 →
    ∀ a z i, i < 16384 →
      q.work < Authority.sparseCost q (Authority.edgeCount d plan en q a z i) →
      e.authority < (Authority.edgeCount d plan en q a z i : Rat) * keyMassLimit →
      Authority.Stream.Compiled d plan en q a z i
  signature : 0 < e.signature → e.signature < 1 → ∀ a z,
    q.work < Signatures.tableWork q (Signatures.rows d plan (instrument actual) q a z).length →
    e.signature < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit →
    Signatures.Order.Compiled d plan q a z
  transcript : Origins.OtherOmissions d plan en q e
  session : Origins.sessionCost e plan.slots q.shares (attempts d.limits) < 1 → ∀ a,
    ¬ Origins.WithinList d plan en q (instrument actual) e a →
    ¬ Generator.Counted d plan en q e (instrument actual) a Origins.Divergence
      (Origins.sessionCost e plan.slots q.shares (attempts d.limits)) →
    Origins.ChannelTest d plan en q (instrument actual) a

public theorem security_of_compilers (env : Environment d plan en q)
    (games : Primitives d plan en q e) (build : CircuitObligations d plan en q e)
    (v : VerifiedImplementation d.address) :
    Security d v (instrument actual) (budget d v plan q e) := by
  have recOK := Recorder.actual_recording d env.clock env.framing
  have ca : Authority.Residual d plan en q e.authority :=
    fun pos small a z i hi cost mass =>
      (build.authority pos small a z i hi cost mass).covers env
  have signing : Signatures.Residual d plan en q (instrument actual) e.signature :=
    fun pos small a z cost mass => (build.signature pos small a z cost mass).actual_covers env
  have pki := Authority.authorization_of_residual env games.ca games.errors ca v _ recOK
  have sig := Signatures.signature_of_residual env games.signature signing v
  have binding := Origins.transcript_cases env games.generator games.signature games.hash
    signing build.transcript v recOK pki
  have sessions := Origins.session_strategies env recOK build.session games.generator games.hash
    games.exchange games.schedule games.finished games.record v
  exact compose env.registry env.clock env.capacity games.errors
    (Environment.model d plan env) recOK ⟨binding,pki,sig,sessions⟩

public theorem complete_of_compilers (witness : Realizable d plan en v)
    (build : ∀ q e relay, Instance d plan en v q e relay → CircuitObligations d plan en q e) :
    Complete d plan en v := by
  refine ⟨witness,?_⟩
  intro q e relay h
  exact ⟨_,assure (security_of_compilers h.environment h.primitives (build q e relay h) v)
    h.small h.delivery⟩

end TlsAuthentication.Conditional
