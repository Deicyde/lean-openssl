module

public import TlsAuthentication.Contract

/-!
# Open reductions for the calibrated first-connect theorem

Only the six tasks in this file are admitted. The checked package contains
`compose`, `assure` and both deductions from those six statements.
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
/-- Prove global single use, origin of each emitted flight and agreement
of key-exchange results with every issued-wire witness. The local server law,
adaptive log projections, entropy and adversary bounds are already proved. -/
public theorem origins (hServer : HonestServer d.game plan) : d.game.ServerOrigins := by
  sorry

set_option warningAsError false in
/-- Instrument the original reference step. No authentication or primitive
hardness assumption is available when reconstructing the successful client. -/
public theorem recording (hClock : d.game.Clock) (hFrame : FramingSafe d) :
    ∃ r, Recording d r := by
  sorry

set_option warningAsError false in
/-- Extract an unissued, correctly signed TBS from a chain or use its issuer's
policy to justify the independent grant. Account for path length and aliases. -/
public theorem authorization
    (env : Environment d plan en q)
    (hCA : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (hErrors : e.Nonnegative) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  sorry

set_option warningAsError false in
/-- Simulate every slot with the multi-key signing/disclosure oracle. Extract
a fresh message with the original verifier, including its randomized checks. -/
public theorem signature
    (env : Environment d plan en q)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (r : Recorder) (hr : Recording d r) :
    d.game.SignatureBound r (budget d v plan q e) := by
  sorry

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
  sorry

private theorem pending : Remaining d plan en v q e :=
  ⟨origins d plan, recording d, authorization d plan en v q e,
    signature d plan en v q e, transcript d plan en v q e, session d plan en v q e⟩

/-- Calibrated risk for the original reference and its supplied implementation.
This corollary depends on the six open tasks. -/
public theorem axiom_tls_authentication_risk
    (env : Environment d plan en q) (games : Primitives d plan en q e)
    (small : (budget d v plan q e).total ≤ maxRisk) :
    ∃ r : Recorder, Security d v r (budget d v plan q e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk :=
  risk_from_six (pending d plan en v q e) env games small

/-- An input certificate is required for the very same deployment, sampler,
implementation, resource vector and relay. All six tasks remain open. -/
public theorem axiom_tls_server_authentication (relay : d.Attacker)
    (h : Instance d plan en v q e relay) :
    ∃ r : Recorder, Assurance d v r relay (budget d v plan q e) :=
  full_from_six (pending d plan en v q e) h

/-- Closing the six reductions would still leave an explicit existence goal.
No global instance or independent binary-equivalence claim is admitted here. -/
public theorem complete_if_realizable (witness : Realizable d plan en v) :
    Complete d plan en v :=
  complete_of_proofs witness (pending d plan en v)

end TlsAuthentication.Conditional
