module

public import TlsAuthentication.Witness.ConcreteDeployment
public import TlsAuthentication.Foundations.TranscriptBound
public import TlsAuthentication.Foundations.CaptureProof
import all Spec

/-!
# Checked specialization of first-connect authentication

Each remaining proof is an explicit argument. In particular the two
estimates below are unfinished protocol reductions, not additional
primitive assumptions. No theorem from the admitted module is imported.
-/

namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Conditional Calibration Spec.TlsConn
attribute [local irreducible] law key secret credential Game.HostUse

variable {derive : Issuance.Derive}
local notation "I" => issuer derive
local notation "R" => Direct.responder front
local notation "D" => deployment I R
local notation "P" => plan I R
local notation "A" => Handshake.program derive front

/-- A local invariant for the actual connect loop, including continuation
state and record boundaries. It cannot inspect a peer, schedule, or future input. -/
@[expose] public def DriverInvariant (derive : Issuance.Derive) (ann : Recorder.Annotation) : Prop :=
  ∀ ω : Tape, law.support ω → ∃ inv, Recorder.Induction
    (deployment (issuer derive) R).address (profile (issuer derive) ω.1.1).cfg ann inv

/-- Two simulator constructions and two remaining numerical reductions.
All four use one recorder with the fixed decoder. Neither peer agreement
nor a bound on the authentication event is supplied in these fields. -/
public structure ProofWork (derive : Issuance.Derive) (ann : Recorder.Annotation)
    (q : Resources) (e : Advantages) : Prop where
  offsets : Authority.OffsetCircuits (deployment (issuer derive) R)
    (enrollment (issuer derive)).book q (Recorder.instrument ann)
  signatures : Signatures.Simulation (deployment (issuer derive) R) (plan (issuer derive) R)
    q (Recorder.instrument ann)
  omission : Origins.OmissionEstimate (deployment (issuer derive) R) (Recorder.instrument ann) q e
  divergence : ∀ a, law.probability ((deployment (issuer derive) R).game.AtFlight
    (Recorder.instrument ann) a Origins.Divergence) ≤
      Origins.sessionCost e (plan (issuer derive) R).slots q.shares
        (attempts (deployment (issuer derive) R).limits) +
      worst (deployment (issuer derive) R) (Meter.Overrun (deployment (issuer derive) R) q.draws)

variable {ann : Recorder.Annotation} {q : Resources} {e : Advantages}
  {v : VerifiedImplementation (deployment (issuer derive) (Direct.responder front)).address}

/-- Assembly at arbitrary resources on the fixed site. In particular the
CA, signature, transcript and session bounds are derived here. -/
public theorem security_of_work (inv : DriverInvariant derive ann)
    (work : ProofWork derive ann q e)
    (env : Environment D P (enrollment I) q)
    (games : Primitives D P (enrollment I) q e)
    (verified : VerifiedImplementation (D).address) :
    Security D verified (Recorder.instrument ann) (budget D verified P q e) := by
  have recOK := Recorder.recording_of_induction D env.clock ann inv
  have pki := Authority.authorization_of_circuits env.clock env.trust
    (fun ω _ => enrollment_canonical derive ω) work.offsets games.ca verified P
  have sig := Signatures.signature_bound (e := e) work.signatures games.signature verified
  have binding := Origins.transcript_bound env.server pki work.signatures games.signature work.omission
  have sessions := Origins.session_bound env.server env.coins _ verified q e work.divergence
  exact Conditional.compose env.registry env.clock env.capacity games.errors
    (Environment.model D P env) recOK ⟨binding, pki, sig, sessions⟩

variable (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
include apart

/-- The original risk target and an exact delivery-based lower bound for
the supported, covered, agreeing event on the specified five-round relay. -/
public theorem assurance_of_work (inputs : DeploymentInputs derive v)
    (games : Direct.Eight I front) (inv : DriverInvariant derive ann)
    (work : ProofWork derive ann resources errors) :
    let recorder := Recorder.instrument ann
    let b := budget D v P resources errors
    Assurance D v recorder A b ∧
    (∀ a, (D).game.strongRisk v.impl recorder a ≤ maxRisk) ∧
    1 - 1 / 2^256 - b.total ≤ law.probability (Good D v recorder A) := by
  have h := (fixed_instance apart inputs).mpr games
  have safe := security_of_work inv work h.environment h.primitives v
  have full := assure safe h.small h.delivery
  refine ⟨full, fun a => Rat.le_trans (safe.implementation a).1 h.small, ?_⟩
  have loss := full.loss
  rw [← delivery_probability apart]
  apply (Rat.add_le_add_right (c := (budget D v P resources errors).total)).mp
  rw [Rat.sub_add_cancel]
  exact loss

/-- The exact original completion predicate, including the existential
witness and *every* qualifying choice of resources, bounds and relay.
The hypothesis supplying the reductions is still open. -/
public theorem complete_of_work (inputs : DeploymentInputs derive v)
    (games : Direct.Eight I front) (inv : DriverInvariant derive ann)
    (proofs : ∀ q e, Environment D P (enrollment I) q →
      Primitives D P (enrollment I) q e → ProofWork derive ann q e) :
    Complete D P (enrollment I) v := by
  refine ⟨fixed_realizable apart inputs games, ?_⟩
  intro q e relay h
  have work := proofs q e h.environment h.primitives
  exact ⟨Recorder.instrument ann, assure
    (security_of_work inv work h.environment h.primitives v) h.small h.delivery⟩

end TlsAuthentication.Witness.Site.Example
