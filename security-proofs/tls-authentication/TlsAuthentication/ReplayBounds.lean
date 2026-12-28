module

public import TlsAuthentication.Provenance
public import TlsAuthentication.Foundations.ReplayResidual
public import TlsAuthentication.Foundations.OmissionReduction
public import TlsAuthentication.Foundations.SessionReduction

/-!
# Authentication from the original games and explicit replay constructions

This file is checked independently of the open reductions in Conditional.
The four constructions below are sufficient proof obligations. They must
still be established for the deployment, including the circuit costs.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

/-- These tasks contain no advantage parameters and no upper bound on
any TLS failure probability. All refer to the same network programs,
sampler, service and limits. -/
public structure Replays (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) : Prop where
  body : Authority.BodyReplay d plan en q
  signatures : Signatures.SampledSimulation d plan q (Recorder.instrument Recorder.actual)
  omission : Origins.OmissionCircuits d plan en q (Recorder.instrument Recorder.actual)
  sessions : Origins.SessionCircuits d plan en q (Recorder.instrument Recorder.actual)

/-- The selective reduction needs an authority player only on the cells
left by the charged compiler and the independent enrollment bound. -/
public theorem security_of_residual (env : Environment d plan en q)
    (games : Primitives d plan en q e) (remaining : Authority.Residual d plan en q e.authority)
    (signing : Signatures.SampledSimulation d plan q (Recorder.instrument Recorder.actual))
    (omitted : Origins.OmissionCircuits d plan en q (Recorder.instrument Recorder.actual))
    (links : Origins.SessionCircuits d plan en q (Recorder.instrument Recorder.actual))
    (v : VerifiedImplementation d.address) :
    Security d v (Recorder.instrument Recorder.actual) (budget d v plan q e) := by
  have recOK := Recorder.actual_recording d env.clock env.framing
  have pki := Authority.authorization_of_residual env games.ca games.errors remaining v _ recOK
  have sig := Signatures.sampled_signature_bound (e := e) env.registry env.coins
    signing games.signature v
  have binding := Origins.transcript_of_circuits env games.errors games.generator
    games.signature games.hash signing omitted v pki
  have sessions := Origins.session_of_circuits (e := e) env links games.generator
    games.hash games.exchange games.schedule games.finished games.record v
  exact compose env.registry env.clock env.capacity games.errors
    (Environment.model d plan env) recOK ⟨binding, pki, sig, sessions⟩

/-- No delivery assumption is used to compute the security bound. -/
public theorem security_of_replays (env : Environment d plan en q)
    (games : Primitives d plan en q e) (work : Replays d plan en q)
    (v : VerifiedImplementation d.address) :
    Security d v (Recorder.instrument Recorder.actual) (budget d v plan q e) :=
  security_of_residual env games (Authority.residual_of_body work.body _)
    work.signatures work.omission work.sessions v

variable {v : VerifiedImplementation d.address} {relay : d.Attacker}

/-- Exactly the original assurance, on the actual instrumented client. -/
public theorem assurance_of_replays (h : Instance d plan en v q e relay)
    (work : Replays d plan en q) :
    Assurance d v (Recorder.instrument Recorder.actual) relay (budget d v plan q e) :=
  assure (security_of_replays h.environment h.primitives work v) h.small h.delivery

/-- The existential deployment must be supplied separately. The theorem
applies to every qualifying choice of resources, games and relay. -/
public theorem complete_of_replays (witness : Realizable d plan en v)
    (work : ∀ q e, Environment d plan en q → Primitives d plan en q e → Replays d plan en q) :
    Complete d plan en v :=
  ⟨witness, fun q e _ h => ⟨_, assurance_of_replays h (work q e h.environment h.primitives)⟩⟩

end TlsAuthentication.Conditional
