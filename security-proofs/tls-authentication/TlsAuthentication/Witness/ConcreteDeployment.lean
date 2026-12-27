module

public import TlsAuthentication.Witness.RelayTransfer
public import TlsAuthentication.Witness.LedgerCanonical
public import TlsAuthentication.Witness.UniformCapacityCertificate
public import TlsAuthentication.Foundations.PathBound
public import TlsAuthentication.Provenance
import all TlsAuthentication.Witness.Site
import all Spec

/-!
# The actual five-round relay and the remaining deployment obligations

No successful execution, exchange output, transcript, price, record size,
or server provenance is supplied as an input. The computational games
are stated separately from the resource, sampling and coverage conditions.
-/

namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Composition Conditional Calibration Spec.TlsConn
attribute [local irreducible] law key secret credential Game.HostUse

variable {derive : Issuance.Derive}
local notation "I" => issuer derive
local notation "R" => Direct.responder front
local notation "D" => deployment I R
local notation "P" => plan I R
local notation "A" => Handshake.program derive front

/-- These outstanding inputs concern every network program or the fixed
sampler and endpoint. None is a bound on TLS authentication failure. -/
public structure DeploymentInputs (derive : Issuance.Derive)
    (v : VerifiedImplementation (deployment (issuer derive) (Direct.responder front)).address) :
    Prop where
  fibers : KeySampling.PreimageBound
  certificates : ∀ ω : Tape, law.support ω →
    Capacity.CertificateBudget (profile (issuer derive) ω.1.1).cfg
  routing : Cost.Routing (deployment (issuer derive) R) (plan (issuer derive) R) resources.endpoint
  signing : Cost.Signing (deployment (issuer derive) R) (enrollment (issuer derive)) resources.endpoint
  exchange : Cost.Exchange resources.endpoint
  domain : Scope.Domain (deployment (issuer derive) R) v
  meter : ∀ a, law.probability (LongPrefix (deployment (issuer derive) R) a) ≤ allowance
  loops : ∀ a, law.probability (Scope.Diverges (deployment (issuer derive) R) a) ≤ allowance

variable (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
  {v : VerifiedImplementation (deployment (issuer derive) (Direct.responder front)).address}

include apart

public theorem execution (inputs : DeploymentInputs derive v) :
    Direct.Execution I front v 616 := by
  have plain := Direct.plain (ca apart)
  exact ⟨front_ready derive, front_sizes I, by decide, by decide, client_steps apart,
    Capacity.connect_calls plain (Capacity.checked_of_certificate plain inputs.certificates) R,
    inputs.routing, inputs.signing, inputs.exchange, inputs.domain, inputs.meter, inputs.loops⟩

/-- The witness uses the exact program of the all-inputs delivery proof.
The calibration and all non-game fields follow before invoking the games. -/
public theorem fixed_instance (inputs : DeploymentInputs derive v) :
    Instance D P (enrollment I) v resources errors A ↔ Direct.Eight I front := by
  refine ⟨fun h => (Direct.games_iff I front).mpr h.primitives, fun games => ?_⟩
  obtain ⟨env, price, _⟩ := Direct.non_game_fields inputs.fibers (ca apart)
    (operational (execution apart inputs))
  exact ⟨env, (Direct.games_iff I front).mp games, price, interoperation apart⟩

public theorem fixed_realizable (inputs : DeploymentInputs derive v) (games : Direct.Eight I front) :
    Realizable D P (enrollment I) v :=
  ⟨resources, errors, A, (fixed_instance apart inputs).mpr games⟩

/-- For any captured execution, without a coverage or computational hypothesis,
an unauthorized key implies an actual CA-game witness in this message. -/
public theorem unauthorized_certificate {rec : Recorder} {attack : (D).Attacker}
    {ω : Tape} {view : Experiment.Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : law.support ω) (cap : Captured rec (D).address ((D).game.sample attack ω) view last t b w)
    (denied : ¬ ((D).publicInput ω).Allows ((D).publicInput ω).cfg.host w.key) :
    ∃ raw, Authority.AtOffset w.certificate.body.items raw ∧
      ((enrollment I).book ω).Forgery raw :=
  Authority.captured_forgery (trust I R (Direct.inventory (ca apart))) (clock I R) hw
    (enrollment_canonical derive ω) cap denied

public theorem authorization {rec : Recorder} {q : Resources} {e : Advantages}
    (verified : VerifiedImplementation (D).address)
    (circuits : Authority.OffsetCircuits D (enrollment I).book q rec)
    (game : AuthorityIntegrity (D).game (enrollment I).book (q.limits 0) e.authority) :
    (D).game.AuthorizationBound rec (budget D verified P q e) :=
  Authority.authorization_of_circuits (clock I R) (trust I R (Direct.inventory (ca apart)))
    (fun ω _ => enrollment_canonical derive ω) circuits game verified P

end TlsAuthentication.Witness.Site.Example
