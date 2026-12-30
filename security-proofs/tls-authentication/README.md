# TLS 1.3 server authentication on the client

This package proves adaptive composition for Axiom's existing
[verification contract](../../spec-framework/Implementation.lean#L62-L74) and applies
it to an initial TLS connection. It imports the original [TLS specification](../../spec/Spec.lean).
All changes are confined to this package. No concrete WASM implementation is bundled here.

**[First-connect status](FIRST-CONNECT.md).** The specified five-round relay
gets a successful, byte-delivered connection with probability exactly
**1 − 2⁻²⁵⁶** under the original law. [The implementation result](TlsAuthentication/Witness/RelayTransfer.lean)
requires a verification certificate covering those calls. Authentication
against arbitrary eligible network programs is still conditional.

[`Experiment.missingFlight_zero`](TlsAuthentication/MissingFlight.lean#L126)
proves the driver term is zero. [Server provenance](TlsAuthentication/Provenance.lean)
is proved for every server satisfying the local model. [Client recording](TlsAuthentication/Foundations/FullRecording.lean#L61-L75)
is proved for every deployment satisfying the clock and framing conditions. The experiment covers one
initial client connection and an atomic, single-use server model.

[CA replay and its work limit](AUTHORIZATION.md) explains the checked circuit construction,
the lower bound for enumerating delivered inputs and the remaining authorization case.
[The executable authority simulator](REDUCTIONS.md#authorization) reconstructs the Certificate body
and selects an unissued certificate on a denied acceptance. Its general circuit cost remains open.

[The recorder independence proof](TlsAuthentication/Foundations/RecordingIndependent.lean#L82) establishes the same measured risk for any two faithful recorders under the framing bound. [The four open reductions](REDUCTIONS.md) describe the new circuits, ideal exchange estimate and remaining work.

[The signing compiler](REDUCTIONS.md#what-a-signing-player-must-compute) uses the verifier's 2,048-byte signature bound. Lean checks its cost and isolates the remaining bit computations on actual executions. [Replay from public inputs and prior replies](REDUCTIONS.md#running-the-client-from-the-signing-games-inputs) recovers the next signing action and complete client log. The terminal decoder reconstructs the accepted fields from simulated API results and events. [The public service circuits](REDUCTIONS.md#replaying-signing-requests-with-public-service-circuits) suffice for every live query. [Direct replay](REDUCTIONS.md#reusing-a-network-round-for-a-signing-query) handles client and disclosure branches once their control wires are available. Lean checks the first round's control wires unconditionally, and covers certain later rounds with varying history lengths. [The terminal circuit](REDUCTIONS.md#finding-the-accepted-signature-in-a-variable-length-flight) recovers the signature, algorithm, digest width and DER leaf from the reassembled plaintext. Choosing a fixed wiring that fits the whole simulation into the original budget remains open.

[The initial offer comparison](REDUCTIONS.md#from-a-captured-clienthello-to-the-exchange-game) covers the public random, session ID and private shares with one generator test. [The resulting bound](TlsAuthentication/Foundations/OfferSession.lean#L92) still depends on the recognition circuit fitting the work budget.

[The retry comparison](REDUCTIONS.md#replaying-both-clienthellos) determines the only possible fresh-share requests before sampling and accounts for the cost of the extended schedule. Its [session theorem](TlsAuthentication/Foundations/GenExecReduction.lean#L39) still requires affordable decision and hash circuits and the remaining channel simulations.

[The adaptive execution proofs](REDUCTIONS.md#what-is-checked-for-adaptive-executions) cover variable enrollment lengths, live signing replies and the first public record discrepancy. [The session inequality](TlsAuthentication/Foundations/SessionSealReduction.lean#L110) prices the remaining missed events. All four universal reductions remain open in [Conditional.lean](TlsAuthentication/Conditional.lean).

[The retry replay proof](REDUCTIONS.md#retrying-after-an-arbitrarily-long-setup) covers arbitrary setup costs. The two offers together have at most one draw that uses fresh host randomness. [The session reduction](TlsAuthentication/Foundations/GenFullAgreement.lean) still requires a bounded decision circuit for the revised observations, the last transcript fields and the channel simulations.

[The field and transcript proofs](REDUCTIONS.md#pricing-the-certificate-and-transcript-programs) bound a Certificate message by 364 entries, characterize the signing comparison by a count of winning samples and implement the initial ClientHello query with no NAND gates. [The composition](TlsAuthentication/Foundations/SignGatesAssembly.lean) still needs the four constructions. The admitted module remains outside the default build.

[The server replay](REDUCTIONS.md#replaying-the-server-with-the-endpoint-circuits) now uses the four supplied endpoint circuits and recovers the exact Certificate body. [The cost proof](TlsAuthentication/Foundations/CaGateAnswer.lean) prices shared gates by their operand addresses. [The first compiled server request](REDUCTIONS.md#compiling-the-first-server-request) uses the actual packet wires when the public width, destination and transmitted length are fixed. Compiling the full replay within this budget for all attacks remains open.

## Deployment witness

[The one-slot experiment](WITNESS.md) instantiates the joint law, Ed25519
signing and a bounded relay. Lean rules out direct independent Ed25519 root
and service enrollment under the support-wide separation requirement.
The [eight-game construction](EIGHT-GAMES.md) adds a signing CA with
concrete certificates and a direct-flight responder. The [client driver proof](CLIENT-ACCEPTANCE.md)
derives both `connect` calls from setup, three random draws and a nonzero
X25519 result on supported inputs outside the retry case. Lean discharges
these conditions for [all such tapes](TlsAuthentication/Witness/AllInputs.lean).
The remaining [deployment inputs](TlsAuthentication/Witness/ConcreteDeployment.lean)
concern key sampling, certificate draw budgets, circuit costs, domain and losses.

## Conditional theorem

[**The revised contract**](CONDITIONAL.md) separates a calibrated deployment
from the four open proofs. The default package proves [generic assembly and
implementation transfer](TlsAuthentication/Assembly.lean#L183-L213), the
[quantitative relay consequence](TlsAuthentication/Assembly.lean#L297-L336)
and [both deductions from six explicit tasks](TlsAuthentication/Contract.lean#L141-L165).
The checked deployment goal [`Complete`](TlsAuthentication/Contract.lean#L168)
requires an actual instance for the specified sampler, service and implementation.
**No such instance is claimed.** [The checked specialization](TlsAuthentication/Witness/FirstConnect.lean)
derives the original conclusion with explicit outstanding hypotheses. The
[calibration](TlsAuthentication/Calibration.lean) checks the numerical arithmetic.

[The checked alternative](TlsAuthentication/Operational.lean#L110) derives the original
assurance or isolates one network program with a quantitative exception.
At the example parameters, [a sufficient structural condition](TlsAuthentication/CalibratedCases.lean#L39)
uses counts and input dependencies to derive all four bounds. The proof
does not establish that condition for all programs. [The nonce interval
theorem](TlsAuthentication/Witness/WindowSecurity.lean) bounds the probability
of any capture matching a prespecified list of up to 2⁴⁰ values at one
13-byte position by 2⁻⁶³ under the example's generator and key separation
hypotheses.

[Conditional.lean](TlsAuthentication/Conditional.lean) is deliberately outside the
default build. Its four `sorry` declarations are the remaining proof assignments.
The headline corollaries in that file depend on those admissions.
[The checked replay theorem](TlsAuthentication/ReplayBounds.lean) derives the
same assurance from four explicit simulation constructions. The
[selective proof](TlsAuthentication/Selective.lean#L44-L84) handles additional
cases by counting or by constructing smaller players. Its remaining
programs and their size bounds are open. The separate command
`lake build +TlsAuthentication.Conditional:olean` reports the four admissions.

[The one-slot nonce theorem](TlsAuthentication/Witness/NonceSecurity.lean#L96-L119)
uses a fixed comparison list and one generator query across all network
schedules. For at most 2³⁸ listed 32-byte values, the probability of any
capture with a listed first ClientHello random is at most the list length
divided by 2²⁵⁶ plus 2⁻⁶⁴. It assumes the example's generator security
bound and separation of the service and issuer keys. The list must be
chosen before the trial.

## Open proof targets

[**Proof handoff**](PROOF_TARGETS.md) lists the agent assignments and the exact
[Lean goal](TlsAuthentication/Targets.lean#L139) for first-connect server authentication.
It specifies the adversary, client recorder, trust directory, server session agreement,
probability bounds and a separate [exact-zero authorization target](TlsAuthentication/Targets/Client.lean#L137).
These are open propositions. The results and original events below are unchanged.

## Reproduce

From the repository root, with the pinned Lean 4.35.0 toolchain, run

```sh
cd security-proofs/tls-authentication
lake build
lake env leanchecker --verbose TlsAuthentication
lake env leanchecker --fresh --verbose TlsAuthentication
```

The default build includes the tests. The first replay checks the package declarations
against their imports. The fresh replay checks the public root and its dependencies from
an empty Lean kernel environment. Both use Lean's kernel. [Checks](TlsAuthentication/Checks.lean)
also restricts the listed theorems to `propext`, `Classical.choice`, and `Quot.sound`.

The [concrete runs](CLIENT-ACCEPTANCE.md#trust-and-reproduction) are a separate
build target because reducing the cryptographic test inputs in the kernel
requires substantial time and memory. [CheckDriver.lean](CheckDriver.lean)
applies the same axiom restriction to those proofs.

## Adaptive composition

[**`Composition.compose`**](TlsAuthentication/Composition.lean#L147) proves that a
covered adaptive trial has the same complete observation under either client. The
clients may use different state types. Setup happens once. A plan chooses the next
call from the preceding reply and may keep a private record of the outside world.
A branch ends at a leaf of this well-founded plan. The environment cannot branch on
client internals, timing, the sequence of host requests, or intermediate diagnostic events.

1. Fix a joint random tape. Use host part zero for setup and part `k + 1` for call `k`.
2. [`run_iff`](TlsAuthentication/Replay.lean) expands the original fixed-list run into
   actual client steps. [`execute_iff`](TlsAuthentication/Composition.lean#L117)
   characterizes an interactive run by this fixed-list run and a consistent branch.
3. Apply the existing one-way correctness proof to the **single completed list** chosen
   by the specification. Equal replies force the same branch, including the same final
   private world. This avoids an extra assumption about coverage of intermediate lists.

[`Covered`](TlsAuthentication/Composition.lean#L141) requires that the specification
terminates and the chosen list, results, host and events meet the implementation's
declared assumptions. The law of the joint tape can have arbitrary finite support
and rational weights. [`probability_eq` and `probability_le`](TlsAuthentication/Composition.lean#L160)
give, for any event on that tape and the completed observation,

```text
Pr[implementation event] = Pr[specification event]          (all positive-weight trials covered)
Pr[implementation event] ≤ Pr[specification event] + Pr[uncovered trial]   (always)
```

A divergent specification counts as uncovered. No probability is conditioned away.
[CompositionChecks](TlsAuthentication/CompositionChecks.lean) exercises state threading,
adaptive calls and host indexing. A toy example attains the bound with probabilities
1, 2/3 and 1/3. Removing the exceptional term would give a false conclusion.

## The TLS experiment

[**`Experiment.risk_eq` and `risk_le`**](TlsAuthentication/Experiment.lean#L179)
instantiate the theorem at `Spec.TlsConn.VerifiedImplementation`. The schedule can
feed or drain the BIO, inspect errors and retry `SSL_connect`. It stops at the first
return of 1. Later calls cannot supply a matching peer retroactively. This particular
experiment excludes connections completed via application reads or writes.

[`accepted_reference`](TlsAuthentication/Acceptance.lean#L79) proves that every covered
acceptance has a unique replayed reference state with `handshakeDone = true` and stage
`connected`. This uses [the actual connect operation](TlsAuthentication/Connect.lean).
The theorem makes no assertion about the implementation's private memory.

Failure is the **joint** event of freshness, acceptance and absence of a partner. The
[partner test](TlsAuthentication/Experiment.lean) checks service name, authorization,
a reported leaf key, a server Finished consistent with its own session, and agreement
on both application secrets with the reference state. An incoming certificate event
is recorded before checking. Its presence alone cannot establish certificate validation.
The game supplies the server sends and freshness and authorization predicates. They
may be arbitrary for substitution. A security proof has to justify their semantics.
An empty send history makes every fresh acceptance a failure.

## Why the driver term is zero

[**`accepted_evidence`**](TlsAuthentication/MissingFlight.lean#L98) starts from a run of
the original client API and an observation identifying a successful connect. It derives
the witness required by the existing [`Evidence`](TlsAuthentication/Obligations.lean)
definition. It requires no freshness, authorization, signing-log or coverage premise.
[**`missingFlight_impossible`**](TlsAuthentication/MissingFlight.lean#L119) rules out
the old event on each individual tape. Consequently, for every finite law in this
package, every sampling function and every policy, Lean proves

```lean
d.probability (AtAccept address sample policy MissingFlight) = 0
```

The proof connects four parts of the driver.

1. [Setup and the schedule](TlsAuthentication/MissingFlight.lean#L27) establish the
   [invariant](TlsAuthentication/Invariant.lean). The [API proof](TlsAuthentication/Api.lean)
   includes failed calls and retries. A failed connection cannot later accept.
2. [Reading records](TlsAuthentication/RecordIteration.lean) preserves the suspended
   program across fragments, alerts and incomplete reads. [Dispatch](TlsAuthentication/NextMessage.lean)
   checks that the decoded message has a type requested by the continuation.
3. [Delivery](TlsAuthentication/Delivery.lean) records the message and resumes the
   [actual driver](TlsAuthentication/Resume.lean). [The last receive](TlsAuthentication/FlightPath.lean)
   must be Finished. Its record boundary leaves no more buffered handshake bytes.
   Both final key changes occur in the same uninterrupted sequence of actions.
4. [Certificate parsing](TlsAuthentication/CertificateEvent.lean) connects the leaf
   accepted by validation to the separate event decoder, even though reporting happens
   before validation. The invariant requires event membership. It does not assert that
   the event list uniquely determines the ordered wire transcript.

The [implementation corollary](TlsAuthentication/MissingFlight.lean#L109) still requires
coverage. The recovered secrets belong to the replayed reference state. The proof
does not show that a successful handshake exists for every configuration.

## Where the security proof stands

[**`Experiment.risk_bound_four`**](TlsAuthentication/MissingFlight.lean#L135) removes
`MissingFlight` from the [original five-term bound](TlsAuthentication/Obligations.lean#L139).
The first three remaining events concern fresh accepting reference executions. With
coverage on every positive-weight tape, [`risk_bound_covered`](TlsAuthentication/MissingFlight.lean#L147)
also removes the fourth term.

| Event | Remaining proof obligation |
| --- | --- |
| `Unauthorized` | Justify the service-to-key binding under explicit trust, clock and issuance assumptions. |
| `NewMessage` | Relate accepted, previously unsigned bytes to an appropriate signature game for the negotiated scheme. |
| `Unmatched` | For a previously signed input, prove a prior matching server send or bound the failures of transcript binding, freshness, key exchange and Finished authentication. |
| Uncovered trial | Discharge the implementation's assumptions and bound any specification divergence. |

The terms need not be disjoint. The signing log is a parameter. Its completeness,
the generation of honest sends, compromise rules and the distribution of randomness
are open obligations. [`rsa_new_message`](TlsAuthentication/Obligations.lean#L38)
extracts the concrete RSA-PSS verification equation and absence of a prior signature
on those bytes. It does not instantiate the [RSA-PSS reduction](../rsa-pss/RsaPss.lean).
[`Aligned.agree`](TlsAuthentication/Alignment.lean) proves equality of the Finished
message and both application secrets from agreement on suite, shared secret, hello
transcript and transcript through CertificateVerify. It does not assume equal output keys.

## What the handshake proof establishes

[`authentication_with_transcript`](TlsAuthentication/Handshake.lean#L126) follows
the [original handshake](../../spec/tls/Client.lean) in both retry branches, with and
without CertificateRequest. It links the **same** checked flight to the accepted
ServerHello handler and the precise encoded EncryptedExtensions and optional
CertificateRequest immediately preceding Certificate. [`PostHello.first_message`](TlsAuthentication/Transcript.lean)
rules out erasing this part of the transcript. Earlier ClientHello and ServerHello bytes,
including the [retry-random exception](../../spec/tls/Messages/KeyExchange.lean#L84-L88),
still need independent reconstruction.

The [certificate](TlsAuthentication/Certificate.lean) supplies the leaf key used for
[CertificateVerify](TlsAuthentication/Signature.lean). [Finished](TlsAuthentication/Finished.lean)
must match the computed body and end its record. [The final two driver actions](TlsAuthentication/Driver.lean)
install the application secrets and enter the connected stage. [`Runs`](TlsAuthentication/Execution.lean)
allows all well-typed action replies and expects receives to have the requested tags.
It contains private proof data and must never be logged. Success is a premise here.
The local Finished tests do not establish a reachable full handshake.
