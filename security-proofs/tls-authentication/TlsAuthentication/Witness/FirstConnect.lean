module

public import TlsAuthentication.Witness.ConcreteDeployment
public import TlsAuthentication.ReplayBounds
import all Spec
import all tls.Records.Protection

/-!
# Checked specialization of first-connect authentication

The remaining circuit constructions and their correctness proofs are explicit
arguments. No theorem from the admitted module is imported.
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

public theorem driver_invariant (derive : Issuance.Derive) : DriverInvariant derive Recorder.actual :=
  fun ω hw => ⟨Recorder.Total _, Recorder.driver_induction _ _ (framing (issuer derive) R ω hw)⟩

/-- The general replay obligations specialized to this one-slot service.
The calibrated error vector is absent from every field. -/
public abbrev ProofWork (derive : Issuance.Derive) (q : Resources) :=
  Replays (deployment (issuer derive) R) (plan (issuer derive) R)
    (enrollment (issuer derive)) q

variable {q : Resources} {e : Advantages}
  {v : VerifiedImplementation (deployment (issuer derive) (Direct.responder front)).address}

/-- Assembly at arbitrary resources on the fixed site. In particular the
CA, signature, transcript and session bounds are derived here. -/
public theorem security_of_work
    (work : ProofWork derive q)
    (env : Environment D P (enrollment I) q)
    (games : Primitives D P (enrollment I) q e)
    (verified : VerifiedImplementation (D).address) :
    Security D verified (Recorder.instrument Recorder.actual) (budget D verified P q e) :=
  security_of_replays env games work verified

variable (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
include apart

/-- The original risk target and an exact delivery-based lower bound for
the supported, covered, agreeing event on the specified five-round relay. -/
public theorem assurance_of_work (inputs : DeploymentInputs derive v)
    (games : Direct.Eight I front)
    (work : ProofWork derive resources) :
    let recorder := Recorder.instrument Recorder.actual
    let b := budget D v P resources errors
    Assurance D v recorder A b ∧
    (∀ a, (D).game.strongRisk v.impl recorder a ≤ maxRisk) ∧
    1 - 1 / 2^256 - b.total ≤ law.probability (Good D v recorder A) := by
  have h := (fixed_instance apart inputs).mpr games
  have safe := security_of_work work h.environment h.primitives v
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
    (games : Direct.Eight I front)
    (proofs : ∀ q e, Environment D P (enrollment I) q →
      Primitives D P (enrollment I) q e → ProofWork derive q) :
    Complete D P (enrollment I) v :=
  complete_of_replays (fixed_realizable apart inputs games) proofs

end TlsAuthentication.Witness.Site.Example
