# TLS 1.3 server authentication on the client

This package proves adaptive composition for Axiom's existing
[verification contract](../../spec-framework/Implementation.lean#L62-L74) and applies
it to an initial TLS connection. It imports the original [TLS specification](../../spec/Spec.lean).
All changes are confined to this package. No concrete WASM implementation is bundled here.

**Status.** The composition theorem and a decomposition of authentication failure are
proved. A small probability of accepting without an authorized peer remains to be proved.
The experiment covers a single client connection. Other sessions can be represented in
the environment, but a model that generates honest peer histories is still needed.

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

## Where the security proof stands

[**`Experiment.risk_bound`**](TlsAuthentication/Obligations.lean#L139) bounds the
implementation risk by the sum of five event probabilities. The first four concern
fresh accepting reference executions. There are no numerical bounds on these terms yet.

| Event | Remaining proof obligation |
| --- | --- |
| `MissingFlight` | Connect the full record driver, including input parsing and suspension, to a checked handshake with the reported key and installed secrets. |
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
