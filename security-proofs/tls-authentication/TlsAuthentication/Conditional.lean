module

public import TlsAuthentication.Foundations

/-!
# Conditional TLS server authentication — UNPROVED

Each theorem below is an assignment. Its proof deliberately contains `sorry`.
This module is not imported by the checked package root. Build it separately
with `lake build +TlsAuthentication.Conditional:olean`. A successful build
elaborates the statements, and does not certify any of these reductions.
-/

namespace TlsAuthentication.Conditional
open Foundations Targets Spec.TlsConn

variable {Ω S : Type} (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
  (n : Nat) (e : Advantages) (v : VerifiedImplementation d.address)

-- Avoid expanding the entire TLS setup while elaborating applications to
-- hCapacity. Use "unfold Game.HostUse" explicitly in the capacity proof.
attribute [local irreducible] Game.HostUse

section Tasks

set_option warningAsError false in
/-- Derive the two public-log projections and server history invariant from
the local transition rules. Establish the honest host law and circuit class. -/
public theorem model
    (hRegistry : Registered d en)
    (hCoins : IndependentCoins d plan en)
    (hServer : HonestServer d.game plan) :
    Model d := by
  sorry

set_option warningAsError false in
/-- Instrument the original reference step. No authentication or primitive
hardness assumption is available when reconstructing the successful client. -/
public theorem recording (hClock : d.game.Clock) :
    ∃ r, Recording d r := by
  sorry

set_option warningAsError false in
/-- Extract an unissued, correctly signed TBS from a chain or use its issuer's
policy to justify the independent grant. Account for path length and aliases. -/
public theorem authorization
    (hClock : d.game.Clock) (hCapacity : d.game.HostUse)
    (hRegistry : Registered d en) (hCoins : IndependentCoins d plan en)
    (hServer : HonestServer d.game plan) (hCost : EndpointSize d plan en n)
    (hTrust : TrustPolicy d.game en.book)
    (hCA : AuthorityIntegrity d.game en.book (reductionLimits n) e.authority)
    (hErrors : e.Nonnegative) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan n e) := by
  sorry

set_option warningAsError false in
/-- Simulate every slot with the multi-key signing/disclosure oracle. Extract
a fresh message with the original verifier, including its randomized checks. -/
public theorem signature
    (hClock : d.game.Clock) (hCapacity : d.game.HostUse)
    (hRegistry : Registered d en) (hCoins : IndependentCoins d plan en)
    (hServer : HonestServer d.game plan) (hCost : EndpointSize d plan en n)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (reductionLimits n) e.signature)
    (r : Recorder) (hr : Recording d r) :
    d.game.SignatureBound r (budget d v plan n e) := by
  sorry

set_option warningAsError false in
/-- Include omitted ordinary ServerHello bytes and retry re-encoding. The
SignatureBound task itself only covers flights that already bind, so this
reduction must also handle fresh signatures on the client's actual input. -/
public theorem transcript
    (hClock : d.game.Clock) (hCapacity : d.game.HostUse)
    (hRegistry : Registered d en) (hCoins : IndependentCoins d plan en)
    (hServer : HonestServer d.game plan) (hCost : EndpointSize d plan en n)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en (reductionLimits n) e.generator)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (reductionLimits n) e.signature)
    (hHash : TranscriptHashSecurity (reductionLimits n) e.hash)
    (r : Recorder) (hr : Recording d r)
    (hPKI : d.game.AuthorizationBound r (budget d v plan n e)) :
    d.game.TranscriptBound r (budget d v plan n e) := by
  sorry

set_option warningAsError false in
/-- A previous signature on the message alone does not identify a peer. Show
that the rest of the same flight is authentic, exclude a second peer and pay
for all games, guesses, replays and failed verification attempts. -/
public theorem session
    (hClock : d.game.Clock) (hCapacity : d.game.HostUse)
    (hRegistry : Registered d en) (hCoins : IndependentCoins d plan en)
    (hServer : HonestServer d.game plan) (hCost : EndpointSize d plan en n)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en (reductionLimits n) e.generator)
    (hHash : TranscriptHashSecurity (reductionLimits n) e.hash)
    (hExchange : KeyExchangeSecurity (reductionLimits n) e.exchange)
    (hSchedule : KeyScheduleSecurity (reductionLimits n) e.schedule)
    (hFinished : FinishedSecurity (reductionLimits n) e.finished)
    (hRecord : RecordSecurity (reductionLimits n) e.record)
    (r : Recorder) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan n e) := by
  sorry

set_option warningAsError false in
/-- Combine the reductions. Derive the worst uncovered mass bound. Use the
existing one-way composition lemmas separately for each event. Derive the
nonvacuity witness from raw relay success less the two failure probabilities. -/
public theorem compose
    (hRegistry : Registered d en) (hClock : d.game.Clock) (hCapacity : d.game.HostUse)
    (hErrors : e.Nonnegative) (hm : Model d)
    (r : Recorder) (hr : Recording d r) (reductions : Reductions d r (budget d v plan n e)) :
    Security d v r (budget d v plan n e) := by
  sorry

end Tasks

set_option warningAsError false in
/-- **Open security theorem.** For the pinned Axiom client and every admissible
adaptive network circuit, bound fresh acceptance without one matching prior
server. Its verified implementation pays the exact additional worst uncovered
mass. Under delivery with success above the bound, also deliver the entire
nonvacuous FullSpec. No intermediate TLS risk bound is a hypothesis here.
The binder v includes the implementation, its declared domain and the proof of
Axiom's original conditional fixed-run equality. -/
public theorem axiom_tls_authentication_risk
    (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (v : VerifiedImplementation d.address)
    (n : Nat) (e : Advantages)
    (hClock : d.game.Clock)
    (hCapacity : d.game.HostUse)
    (hRegistry : Registered d en)
    (hCoins : IndependentCoins d plan en)
    (hTrust : TrustPolicy d.game en.book)
    (hServer : HonestServer d.game plan)
    (hCost : EndpointSize d plan en n)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en (reductionLimits n) e.generator)
    (hCA : AuthorityIntegrity d.game en.book (reductionLimits n) e.authority)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (reductionLimits n) e.signature)
    (hHash : TranscriptHashSecurity (reductionLimits n) e.hash)
    (hExchange : KeyExchangeSecurity (reductionLimits n) e.exchange)
    (hSchedule : KeyScheduleSecurity (reductionLimits n) e.schedule)
    (hFinished : FinishedSecurity (reductionLimits n) e.finished)
    (hRecord : RecordSecurity (reductionLimits n) e.record) :
    ∃ r : Recorder, Security d v r (budget d v plan n e) := by
  sorry

set_option warningAsError false in
/-- **Open nonvacuous first-connect theorem.** One admissible relay delivers
causally and gets a raw successful connect with probability above the proposed
error budget. No prior match or coverage is assumed for those successes.
The conclusion requires all twenty obligations and both bounds for every
adversary. The preceding risk theorem does not need an interoperability premise. -/
public theorem axiom_tls_server_authentication
    (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (v : VerifiedImplementation d.address)
    (n : Nat) (e : Advantages)
    (hClock : d.game.Clock)
    (hCapacity : d.game.HostUse)
    (hRegistry : Registered d en)
    (hCoins : IndependentCoins d plan en)
    (hTrust : TrustPolicy d.game en.book)
    (hServer : HonestServer d.game plan)
    (hCost : EndpointSize d plan en n)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en (reductionLimits n) e.generator)
    (hCA : AuthorityIntegrity d.game en.book (reductionLimits n) e.authority)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (reductionLimits n) e.signature)
    (hHash : TranscriptHashSecurity (reductionLimits n) e.hash)
    (hExchange : KeyExchangeSecurity (reductionLimits n) e.exchange)
    (hSchedule : KeyScheduleSecurity (reductionLimits n) e.schedule)
    (hFinished : FinishedSecurity (reductionLimits n) e.finished)
    (hRecord : RecordSecurity (reductionLimits n) e.record)
    (relay : d.Attacker)
    (hDelivery : Interoperates d relay (budget d v plan n e).total) :
    ∃ r : Recorder, d.game.FullSpec v r relay (budget d v plan n e) := by
  sorry

end TlsAuthentication.Conditional
