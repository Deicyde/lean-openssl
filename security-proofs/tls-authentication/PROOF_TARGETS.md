# TLS 1.3 server authentication at first connect

**Current proof entry point.** See the [conditional theorem and hypotheses](CONDITIONAL.md)
for the four open proofs and the separate deployment-existence requirement. This document describes the underlying target
and more general experiment. The conditional theorem fixes the circuit interpreter and
uses a server with atomic release of each successful signature and its Finished flight.

**Status — open specification.** Start with [`Game.FullSpec`](TlsAuthentication/Targets.lean#L139).
The declarations under [Targets](TlsAuthentication/Targets) define propositions. Importing them
checks that the statements are well formed. No theorem in those files asserts that they hold.
The existing [`missingFlight_zero`](TlsAuthentication/MissingFlight.lean#L126) theorem remains proved.

## What would count as a proof?

Fix one deployment and its security parameters before choosing the adversary. For every eligible
adaptive program, bound the probability that the client first returns 1 from `SSL_connect`
while fresh and lacks agreement with exactly one authorized server session. The session must
have received the client's offer, signed the correct bytes, and sent the matching Finished
before that return. Prove the bound for Axiom's reference client and for an implementation
carrying its [verification contract](../../spec-framework/Implementation.lean#L62-L74).

This is one client connection, with many possible server sessions and cross-session queries.
It covers certificate-based server authentication on the normal and retry paths, including
an optional CertificateRequest. The client may respond with an empty certificate list.
It makes no claim about authentication of a client, injectivity across several clients,
receipt of the client's Finished by the server, resumption, PSKs, 0-RTT, application traffic
security, secrecy, availability, side channels or connections completed via reads or writes.

The protocol references are [RFC 9846 §4.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.1),
[§4.5.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.2) and
[Appendix F.1](https://www.rfc-editor.org/rfc/rfc9846.html#appendix-F.1).
The precise claim here is [the Lean predicate](TlsAuthentication/Targets/Peer.lean#L108).
It does not certify conformance to every RFC requirement.

## Lean entry points

Run this import and signature check in a separate file. These are existing names to prove
as theorem **types**. Give the proofs their own names.

```lean
import TlsAuthentication.Targets
open Spec.TlsConn TlsAuthentication.Targets
variable {Ω S A : Type} (g : Game Ω S A)
  (v : VerifiedImplementation g.address) (r : Recorder) (relay : A) (e : Budget)
#check g.Assemble v r relay e
#check g.FullSpec v r relay e
#check g.UnauthorizedZero
#check g.ClosedTrustTransfer r e
#check g.ClosedProfile v r relay e
```

| Deliverable | Required result |
| --- | --- |
| [Generic composition](TlsAuthentication/Targets.lean#L133) | Proved by [`Conditional.assemble`](TlsAuthentication/Assembly.lean#L207) for arbitrary parameters. |
| [Deployment result](TlsAuthentication/Targets.lean#L139) | Prove `g.FullSpec v r relay e` for the fixed parameters, including **every** field of [`Obligations`](TlsAuthentication/Targets.lean#L109) and all three conclusions. |
| [Optional exact-zero result](TlsAuthentication/Targets.lean#L151) | Prove `g.ClosedProfile v r relay e` for a justified restricted deployment. This adds `e.pki = 0` and the original `g.UnauthorizedZero`. |

A proof of `Assemble` alone is a conditional composition theorem. A proof that some easy
game exists does not settle the deployment claim. If a real implementation is unavailable,
keep `v` and a proof of its coverage obligations explicit and label the result conditional.
The revised contract sets numerical targets. Supplying the implementation, sampler,
credential distribution, resource proofs and actual game bounds remains open.

## Experiment and trust assumptions

1. **Choose the deployment.** Fix `Ω` (joint tapes), `S` (private service state), `A`
   (adversary representation), the [game](TlsAuthentication/Targets/Game.lean), the target
   implementation, recorder, relay, limits and five bounds. Use exact rational probabilities
   from [`Law`](TlsAuthentication/Probability.lean). Require nonnegative bounds with sum
   strictly below 1. This excludes the trivial bound of 1. A practically useful number still
   needs justification. A claim of asymptotic negligibility needs a separate family of games.
2. **Publish the service identity before interaction.** An independent directory grants
   an exact name and leaf public key for the half-open interval `[start, stop)`. Times are
   seconds since the epoch. Fix the reference-name normalization, trust anchors, permitted
   issuers, certificate distribution, key ownership, revocation policy and clock model.
   `Published` checks the public certificate index for each key and gives every private
   service credential a disclosure handle. A public certificate identifies a key. The
   directory is the source of authority. Never compute grants from the client's verdict.
3. **Sample the joint tape.** [`HostLaw` and `HostUse`](TlsAuthentication/Targets/Environment.lean#L64)
   demand uniform independent host bytes through the specified grid, independent of public
   data and the private initial server state. The grid includes setup and one part per
   possible call. Every reference execution must stay within it. The epoch is constant for
   one experiment. Supply and justify the server key generation, private coins, credential
   issuance and all dependencies separately. These distributions are deployment parameters.
4. **Choose an attacker before the draw.** [`AdversaryClass`](TlsAuthentication/Targets/Adversary.lean#L124)
   requires both inclusions between the game's programs and the specified deterministic
   adaptive NAND circuits, using one representative across all supported tapes. Each round
   sees serialized public data and past public replies. The circuit description size charges
   addresses, gates, packet capacity and output bits. The second limit counts rounds.
   The circuit may feed, drain, inspect errors, connect, query a chosen server session,
   reveal a directory credential, or stop. Independent random coins require a separate
   mixture argument. Machine time or query counts in a primitive reduction need their own
   translation from these limits.
5. **Run to the first success.** [`compile` and `history`](TlsAuthentication/Targets/Game.lean)
   use the same script, initial state and replies. The challenger records client calls,
   server input and output, and disclosures. The server records private signs and finishes.
   A successful connect stops the interaction, including the private log. No later send
   repairs an earlier failure. A target is fresh exactly when no key authorized for this
   service at the epoch has been disclosed by that cut. Other-service disclosures are
   allowed. There is no separate ephemeral, client-state or CA compromise oracle.
   Prove that key aliases cannot expose an active credential through an untracked handle.
6. **Exclude empty experiments.** [`Nonvacuous`](TlsAuthentication/Targets.lean#L86) requires
   a relay that forwards causally on every completed reference run, uses one server and
   never corrupts. On a positive mass of tapes it must deliver both streams, obtain covered
   success and satisfy full agreement. This is a reachability check, not a reliability rate.

The parameterized server still needs an independently reviewed implementation. Its
`credential`, `publicKey`, `sign`, `keyExchange`, `ephemeral` and `receive` must denote the
declared algorithms and key material. Prove that the log records every real signing query,
that only the intended key is disclosed, and that the service transcript follows its actual
state machine. An arbitrary function can pass a consistency test against itself. Record
these construction and distribution proofs with the deployment. The abstract interface
alone cannot establish that a chosen deployment represents a real service.

## What counts as agreement?

[`Bad`](TlsAuthentication/Targets/Peer.lean#L117) means a successful connect in the public
log, freshness in that execution's history, and failure of any part of the following test.

- **One client execution.** [`Captured`](TlsAuthentication/Targets/Client.lean#L101) uses the
  same setup, actual API calls, replies, host parts, events, clock, DRBG draws and final
  connected state. The deterministic recorder erases to the original step even for
  unsuccessful and looping calls. Its extractor must identify one trace, wire exchange
  and checked flight. The actual ClientHello builders and ServerHello handler determine
  the effective offer and the session used for validation.
- **Network bytes.** [`FromBIO`](TlsAuthentication/Targets/Records.lean) connects all feeds,
  drains and pending buffers to the clear hellos and protected records. Check fragmentation,
  record sequence numbers, alerts, compatibility CCS and the Finished boundary. Account
  for unread input and undrained output. The test compares handshake streams and permits
  different transport packetization.
- **Independent transcript.** [`Wire.Binds`](TlsAuthentication/Targets/Transcript.lean)
  checks framed bytes from ClientHello through Finished. Retry uses the synthetic
  `message_hash`, HRR and ClientHello2. Include the final ServerHello, EncryptedExtensions,
  optional CertificateRequest, Certificate, server-context CertificateVerify and Finished
  at their respective hash cutoffs. The [upstream retry-random exception](../../spec/tls/Messages/KeyExchange.lean#L84-L88)
  must be proved irrelevant on accepted runs or charged to the transcript term.
- **One prior peer.** [`ReceivedOffer`, `Issued` and `UniquePeer`](TlsAuthentication/Targets/Peer.lean)
  tie the exact offers, signature scheme, signed input, signature bytes and valid Finished
  to one identifier. HRR output precedes the second offer. Signing precedes the Finished
  entry. The service returns the protected flight in the corresponding reply, which the
  network may fragment. The peer uses the requested name, authorized leaf key, same offer,
  suite, shared secret, hello transcript, pre-Finished transcript and Finished. Its server
  application secret equals the reference client's read secret and its client application
  secret equals the write secret. No second identifier may also match. The implementation
  need only have the same covered observation. Its private memory is outside this claim.

## Probability statement

For **each** eligible adversary, score the joint event on the original tape law. There is
no division by the probability of success, freshness, termination or coverage.

```text
Pr[reference Bad]       ≤ εtranscript + εpki + εsignature + εsession
Pr[implementation Bad]  ≤ εtranscript + εpki + εsignature + εsession + εcoverage
```

[Both inequalities](TlsAuthentication/Targets.lean#L97) must also hold for the original
[`Experiment.Failure`](TlsAuthentication/Experiment.lean#L165). The first four terms below
use [`AtFlight`](TlsAuthentication/Targets.lean#L44) on fresh successful reference executions.
A union bound permits overlap. None of the terms may be selected after observing the attacker.

| Open proof | Event to bound |
| --- | --- |
| `TranscriptBound` | The recorded flight fails any independent transcript binding. |
| `AuthorizationBound` | Its validated leaf key lacks an active grant for the exact reference name. |
| `SignatureBound` | Binding and authorization hold, but there is no prior signing query with this key and message. |
| `SessionBound` | Binding and authorization hold and that message was signed, but exactly one matching peer cannot be established. This includes ambiguity, replay, different signatures on the same input, incomplete sessions and Finished mismatches. |
| `CoverageBound` | The reference diverges or the completed trial falls outside the verified implementation's assumptions. |

The [existing four-term theorem](TlsAuthentication/MissingFlight.lean#L135) remains intact.
It uses the older existential flight witnesses. The new bound separately checks the
independently reconstructed transcript and uses the flight recorded on the actual execution.
It does not silently identify the respective terms.

## Assignable proof tasks

The table maps the underlying obligations to work items. For the current profile,
import `TlsAuthentication` and see the [checked reductions and remaining work](FIRST-CONNECT.md). The [six fields](TlsAuthentication/Contract.lean#L83-L124) include the proved server provenance field.
Build independent files against the checked modules. Avoid importing the admitted proofs.

| File | Deliverable and proof boundary |
| --- | --- |
| [Assembly.lean](TlsAuthentication/Assembly.lean) | Complete. Both failure bounds, transfer, coverage and relay deductions are proved. |
| `Profile.lean` | Supply the external law, authority, sampler and service, including randomized enrollment, framing, local circuit bounds, the clock and host-use proof. [Population](TlsAuthentication/Foundations/Population.lean) proves the host-law projection, adversary class and depth. |
| `Server.lean` | Prove `ServerOrigins`. [Local behavior](TlsAuthentication/Foundations/ServerLocal.lean) and [history projections](TlsAuthentication/Foundations/Projection.lean) are checked. The current service excludes abandoned successful signatures. |
| `Recorder.lean` | Construct `r`. Prove `Erases`, `CaptureAll`, `UniqueCapture` and `ValidationTime`. Reuse [the driver proof](TlsAuthentication/MissingFlight.lean#L98) and [the handshake proof](TlsAuthentication/Handshake.lean#L126). Their existing existential witnesses alone are insufficient. |
| `Records.lean` | Prove `RecordFaithful` from the actual BIO and record driver, then establish `TranscriptBound` for both hello paths and both CertificateRequest cases. |
| `Trust.lean` | Prove `AuthorizationBound` for the fixed trust model. Account for CA misissuance, verifier deviations, identity normalization, time and revocation. Optionally pursue the exact-zero target below. |
| `Signatures.lean` | Prove `SignatureBound` for every reachable scheme. [`rsa_new_message`](TlsAuthentication/Obligations.lean#L38) gives a verification equation. Connecting it to [the RSA-PSS result](../rsa-pss/RsaPss/Proofs/Security.lean) requires key generation, oracle, hash-model, cost and multi-key arguments. Handle ECDSA and Ed25519 or prove them unreachable. |
| `Sessions.lean` | Prove `SessionBound`. Account for transcript collisions, re-signing, key-exchange agreement, cross-session replay, Finished and record authentication, and peer uniqueness. [`Aligned.agree`](TlsAuthentication/Alignment.lean) is useful after establishing alignment. Ordinary new-message unforgeability does not settle this case. |
| `Deployment.lean` | Prove `Realizable d plan en v` for fixed inputs. Supply a relay with raw success above 99% and establish all game and pricing conditions. [`complete_of_proofs`](TlsAuthentication/Contract.lean#L174) then combines that witness with the completed reductions. |

## Exact zero for the original Unauthorized event

[`UnauthorizedZero`](TlsAuthentication/Targets/Client.lean#L137) retains
[`Experiment.Unauthorized`](TlsAuthentication/Obligations.lean#L85) unchanged. It quantifies
over **all** eligible adversaries and the old event may select **any** qualifying `Evidence`
witness. By contrast, the new authorization term checks the recorded flight. An arbitrary
policy can make every run fresh and reject every key. Under that policy any successful
reference connect supplies an unauthorized witness by [`accepted_evidence`](TlsAuthentication/MissingFlight.lean#L98).
A policy-independent zero theorem would thus require ruling out successful connects.

One sufficient path is [`ClosedTrustTransfer`](TlsAuthentication/Targets.lean#L145). Relate
the captured validation to the real epoch and prove that every certificate key reported
in that observation is the same. Prove `ClosedTrust` from independently justified trust
restrictions. It quantifies over **every** path the validator could accept, even one that
an efficient attacker could never construct. Ordinary computational unforgeability does
not make such paths impossible. If this route is too strong, prove the original zero
statement directly on reachable runs or retain a quantified PKI error. Neither assuming
the zero statement nor redefining authorization as validator acceptance closes this task.

## Review and reproduce

Freeze the upstream [client](../../spec/tls/Client.lean), [framework](../../spec-framework/Implementation.lean),
legacy events and target definitions. Report a counterexample or an unachievable premise
before proposing any change. Keep private traces and coins in proof data only.

Check that dropping EncryptedExtensions, changing the signature context, swapping traffic
directions, using a different session, sending Finished after acceptance, or adding a second
matching peer breaks the intended test. A repeated message with a new signature belongs
in the session case. A relay that guesses bytes ahead of delivery must fail the prefix
check. A game with no successful connection must fail `Nonvacuous`.

Run from `security-proofs/tls-authentication` on `ffmain` with the pinned toolchain.

```sh
lake build
lake env leanchecker --verbose TlsAuthentication.Targets
lake env leanchecker --fresh --verbose TlsAuthentication
```

Build each new module explicitly, for example `lake build +TlsAuthentication.Assembly:olean`.
Import finished proof modules from the package root so the default build and fresh replay
include them. Inspect `#print axioms` on each **theorem** and extend [Checks](TlsAuthentication/Checks.lean).
Remove the designated proof holes as each task closes. Introduce no axioms or opaque
security oracles. A conditional result must list
its remaining hypotheses. A checked definition is never evidence of its own truth.
