module

public import TlsAuthentication.Witness.FlightSize
public import TlsAuthentication.Witness.Ledger
public import TlsAuthentication.Witness.Residual
public import TlsAuthentication.Witness.Issuance
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# Deployment construction with exactly eight cryptographic hypotheses

`Eight` contains only the eight games at the illustrative calibration.
The operations, policy and implementation-domain proofs are separate in
`Operational`. No claim that those proofs follow from the games is made.
-/
namespace TlsAuthentication.Witness.Site.Direct
open Targets Foundations Calibration Composition Conditional Spec.TlsConn

attribute [local irreducible] law key secret sign credential publicKey
  Spec.TlsConn.setup Spec.TlsConn.step Game.HostUse

variable (issue : Issuer) (f : Front)

/-- Both signing and enrollment use this same deployed site. The numerical nonnegativity proof is supplied below. -/
public structure Eight : Prop where
  generator : GeneratorSecurity (deployment issue (responder f)) (plan issue (responder f))
    (enrollment issue) resources.generator errors.generator
  ca : AuthorityIntegrity (deployment issue (responder f)).game (enrollment issue).book
    (resources.limits 0) errors.authority
  signature : SignatureSecurity (deployment issue (responder f)).game
    (plan issue (responder f)).signCoins 1 (resources.limits 64) errors.signature
  hash : TranscriptHashSecurity (resources.limits 1) errors.hash
  exchange : KeyExchangeSecurity (resources.limits 0) errors.exchange
  schedule : KeyScheduleSecurity (resources.limits 16) errors.schedule
  finished : FinishedSecurity (resources.limits 1) errors.finished
  record : RecordSecurity resources.records errors.record

public theorem games_iff :
    Eight issue f ↔ Primitives (deployment issue (responder f))
      (plan issue (responder f)) (enrollment issue) resources errors := by
  constructor
  · intro h
    exact ⟨feasible_arithmetic.1, h.generator, h.ca, h.signature, h.hash,
      h.exchange, h.schedule, h.finished, h.record⟩
  · intro h
    exact ⟨h.generator, h.ca, h.signature, h.hash, h.exchange, h.schedule,
      h.finished, h.record⟩

/-- These three statements are about client steps, a public selector and
the X25519 result on the actual offer. They imply the quantified probability
threshold without an assumed success mass or a conditioning operation. -/
public structure ClientSteps : Prop where
  first : ∀ ω : Tape, law.support ω → ∀ st,
    (setup #v[127,0,0,1] (profile issue ω.1.1).cfg).run.run (gridHost epoch ω.2 0) = .done st →
    ∃ mid : Spec.TlsConn.State,
      stepAt (spec #v[127,0,0,1]) (gridHost epoch ω.2) 0 st .connect =
        .done (mid, .ret (-1)) ∧ mid.transport.output.length = 191
  selectedRequest : ∀ ω, law.support ω → ¬ Reserved ω → ∀ mid, Started issue ω mid →
    Active issue f ω mid
  second : ∀ ω, law.support ω → ¬ Reserved ω → ∀ mid, Started issue ω mid →
    let ys := response issue (responder f) ω mid
    ys ≠ [] → ∃ last,
      stepAt (spec #v[127,0,0,1]) (gridHost epoch ω.2) 3
        (Bio.appendInput (Bio.emptyOutput mid) ys) .connect = .done (last, .ret 1)

public theorem local_interop {width : Nat} (plain : Plain issue)
    (ready : Ready issue f) (sizes : Sizes issue f width) (steps : ClientSteps issue f) :
    LocalInterop issue (responder f) width where
  start := by
    intro ω hw
    obtain ⟨st, init, _⟩ := setup_ok plain ω
    obtain ⟨mid, first, le⟩ := steps.first ω hw st init
    exact ⟨mid, st, init, first, le⟩
  lengths := lengths issue f width ready sizes
  finish := by
    intro ω hw fresh mid started
    have ok := nonempty issue f ready ω hw fresh mid (steps.selectedRequest ω hw fresh mid started)
    exact ⟨ok, steps.second ω hw fresh mid started ok⟩

/-- The remaining operational proof tasks for the selected issuance and
front end. These are sufficient conditions. A different deployment could
use different widths or allow additional exceptional tapes. -/
public structure Execution (v : VerifiedImplementation (deployment issue (responder f)).address)
    (width : Nat) : Prop where
  ready : Ready issue f
  sizes : Sizes issue f width
  lo : 2 ≤ width
  hi : width ≤ 8192
  client : ClientSteps issue f
  entropy : HostUse.connectCalls (deployment issue (responder f))
  routing : Cost.Routing (deployment issue (responder f)) (plan issue (responder f))
    resources.endpoint
  signing : Cost.Signing (deployment issue (responder f)) (enrollment issue) resources.endpoint
  exchange : Cost.Exchange resources.endpoint
  domain : Scope.Domain (deployment issue (responder f)) v
  meter : ∀ a, law.probability (LongPrefix (deployment issue (responder f)) a) ≤ allowance
  loops : ∀ a, law.probability (Scope.Diverges (deployment issue (responder f)) a) ≤ allowance

/-- The fixed certificate widths are discharged by the example CA. -/
public structure Operational (v : VerifiedImplementation (deployment issue (responder f)).address)
    (n m width : Nat) : Prop extends Execution issue f v width where
  certificates : CertificateWidths issue n m

variable {issue : Issuer} {f : Front}
    {v : VerifiedImplementation (deployment issue (responder f)).address} {n m width : Nat}

/-- All inputs here are independent of any choice of successful network log.
The witness uses the actual five-round program with computed public width. -/
public theorem build_checks (valid : InventoryFor issue) (plain : Plain issue)
    (service : ServiceFibers) (roots : RootFibers issue)
    (ops : Operational issue f v n m width) (crypto : Eight issue f) :
    Site.Checks issue (responder f) v (relayWidths n m width)
      (public_bound issue ops.certificates width) (by exact (show 191 ≤ 8192 by decide)) ops.hi := by
  have localProof := local_interop issue f plain ops.ready ops.sizes ops.client
  have capacity := (HostUse.connect_iff (deployment issue (responder f))
    (by exact (show 192 ≤ 256 by decide)) (fun ω _ => plain ω.1.1)).mpr ops.entropy
  exact ⟨⟨valid⟩, service, roots, selected issue f ops.ready, capacity,
    circuits_of_widths issue _ valid ops.certificates ops.routing ops.signing ops.exchange,
    (games_iff issue f).mp crypto, (losses_iff plain ops.domain).mpr ⟨ops.meter, ops.loops⟩,
    (show 2 ≤ 191 by decide), ops.lo,
    public_openings issue _ localProof valid ops.certificates ops.hi,
    ordinary_mass _ (normal_of_ordinary issue _ localProof valid ops.certificates ops.lo ops.hi)⟩

public theorem realizable (valid : InventoryFor issue) (plain : Plain issue)
    (service : ServiceFibers) (roots : RootFibers issue)
    (ops : Operational issue f v n m width) (crypto : Eight issue f) :
    Realizable (deployment issue (responder f)) (plan issue (responder f)) (enrollment issue) v :=
  realizable_of_checks (build_checks valid plain service roots ops crypto)

/-- A theorem uniform in all verification domains, with no non-game
hypothesis, would force the game assumptions themselves to be false.
The implementation code in the counterexample is literally the same. -/
public theorem universal_iff (issue : Issuer) (f : Front)
    (v : VerifiedImplementation (deployment issue (responder f)).address) :
    (∀ w : VerifiedImplementation (deployment issue (responder f)).address,
      w.impl = v.impl → Eight issue f →
        Realizable (deployment issue (responder f)) (plan issue (responder f))
          (enrollment issue) w) ↔ ¬ Eight issue f := by
  constructor
  · intro all crypto
    exact Scope.excludes_witness v (all (Scope.beforeConnect v) rfl crypto)
  · exact fun no _ _ crypto => (no crypto).elim

end TlsAuthentication.Witness.Site.Direct
