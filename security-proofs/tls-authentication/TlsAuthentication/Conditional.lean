module

public import TlsAuthentication.Synthesis

/-!
# Open reductions for the calibrated first-connect theorem

Four construction tasks remain open. Signing and transcript binding
share a single construction for the actual recorder. All transfers
to arbitrary complete and faithful recorders are checked separately.
The checked root separately proves server provenance and client recording.
The two headline corollaries here inherit the outstanding admissions.
No witness for `Realizable` is postulated or inferred.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn

variable {Ω S : Type}
attribute [local irreducible] Game.HostUse

variable (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
  (v : VerifiedImplementation d.address) (q : Resources) (e : Advantages)

set_option warningAsError false in
/-- Extract an unissued, correctly signed TBS from a chain or use its issuer's
policy to justify the independent grant. Account for path length and aliases. -/
public theorem authorization
    (env : Environment d plan en q)
    (hCA : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (hErrors : e.Nonnegative) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  suffices pending : Authority.Residual d plan en q e.authority from
    Authority.authorization_of_residual env hCA hErrors pending v r hr
  intro positive nontrivial a z i hi cost mass
  by_cases localBytes : Authority.Columns.Feasible d plan en q a z i
  · exact (localBytes.compiled env).covers env
  by_cases code : Authority.Stream.Compiled d plan en q a z i
  · exact code.covers env
  sorry

set_option warningAsError false in
private theorem signing_work (env : Environment d plan en q) :
    Signatures.Residual d plan en q (Recorder.instrument Recorder.actual) e.signature := by
  intro positive small a z cost mass
  by_cases fits : Signatures.Order.Synthesis.work d plan q a z ≤ q.work
  · exact Signatures.Order.Synthesis.covers env fits
  by_cases code : Signatures.Order.Compiled d plan q a z
  · exact code.actual_covers env
  sorry

/-- Simulate every slot with the multi-key signing/disclosure oracle. Extract
a fresh message with the original verifier, including its randomized checks. -/
public theorem signature
    (env : Environment d plan en q)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (r : Recorder) (hr : Recording d r) :
    d.game.SignatureBound r (budget d v plan q e) := by
  exact Signatures.transfer secret_agreement env.clock env.framing hr
    (Signatures.signature_of_residual env hSignature (signing_work d plan en q e env) v)

set_option warningAsError false in
/-- Include omitted ordinary ServerHello bytes and retry re-encoding. The
SignatureBound task itself only covers flights that already bind, so this
reduction must also handle fresh signatures on the client's actual input. -/
public theorem transcript
    (env : Environment d plan en q)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en q.generator e.generator)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hHash : TranscriptHashSecurity (q.limits 1) e.hash)
    (r : Recorder) (hr : Recording d r)
    (hPKI : d.game.AuthorizationBound r (budget d v plan q e)) :
    d.game.TranscriptBound r (budget d v plan q e) := by
  refine Origins.transcript_cases env hGenerator hSignature hHash
    (signing_work d plan en q e env) ?_ v hr hPKI
  intro a uncounted
  have expensive : Generator.Dictionary.price q
      (Generator.Dictionary.inputs d plan en q a Origins.SignedOmission).length > q.work ∨
      e.hash * 256^32 <
        ((Generator.Dictionary.inputs d plan en q a Origins.SignedOmission).length : Rat) := by
    by_cases fit : Generator.Dictionary.price q
        (Generator.Dictionary.inputs d plan en q a Origins.SignedOmission).length ≤ q.work
    · exact .inr (Rat.not_le.mp (fun few => uncounted (Generator.Dictionary.sparse env fit few)))
    · exact .inl (Nat.lt_of_not_ge fit)
  sorry

set_option warningAsError false in
/-- A previous signature on the message alone does not identify a peer. Show
that the rest of the same flight is authentic, exclude a second peer and pay
for all games, guesses, replays and failed verification attempts. -/
public theorem session
    (env : Environment d plan en q)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en q.generator e.generator)
    (hHash : TranscriptHashSecurity (q.limits 1) e.hash)
    (hExchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (hSchedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (hFinished : FinishedSecurity (q.limits 1) e.finished)
    (hRecord : RecordSecurity q.records e.record)
    (r : Recorder) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan q e) := by
  refine Origins.ShareCases.sessions env hr ?_ hGenerator hHash hExchange hSchedule hFinished hRecord v
  intro small a outsideList outsideDetector
  sorry

private theorem pending : Remaining d plan en v q e :=
  ⟨origins d plan, recording d, authorization d plan en v q e,
    signature d plan en v q e, transcript d plan en v q e, session d plan en v q e⟩

/-- Calibrated risk for the original reference and its supplied implementation.
This corollary depends on the four open tasks. -/
public theorem axiom_tls_authentication_risk
    (env : Environment d plan en q) (games : Primitives d plan en q e)
    (small : (budget d v plan q e).total ≤ maxRisk) :
    ∃ r : Recorder, Security d v r (budget d v plan q e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk :=
  risk_from_six (pending d plan en v q e) env games small

/-- An input certificate is required for the very same deployment, sampler,
implementation, resource vector and relay. Four tasks remain open. -/
public theorem axiom_tls_server_authentication (relay : d.Attacker)
    (h : Instance d plan en v q e relay) :
    ∃ r : Recorder, Assurance d v r relay (budget d v plan q e) :=
  full_from_six (pending d plan en v q e) h

/-- Closing the remaining reductions would still leave an explicit existence goal.
No global instance or independent binary-equivalence claim is admitted here. -/
public theorem complete_if_realizable (witness : Realizable d plan en v) :
    Complete d plan en v :=
  complete_of_proofs witness (pending d plan en v)

end TlsAuthentication.Conditional
