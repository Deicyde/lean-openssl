# Conditional server authentication for the pinned Axiom client

**Open theorem.** [`axiom_tls_server_authentication`](TlsAuthentication/Conditional.lean#L157-L181)
and [`axiom_tls_authentication_risk`](TlsAuthentication/Conditional.lean#L127-L149)
each have an admitted proof. Seven intermediate proofs are also open. All nine
`sorry` terms live in [Conditional.lean](TlsAuthentication/Conditional.lean).
The package root exports [the definitions](TlsAuthentication/Foundations.lean)
and excludes this module. No deployed implementation or numerical security level
has been established.

The client is always [`Spec.TlsConn.spec`](../../spec/Spec.lean#L23) at upstream revision
`a539d74`. The [deployment constructor](TlsAuthentication/Foundations/Randomness.lean#L14-L38)
has no field for replacement client code or for an attacker interpreter. The attacker type is
the entire subtype of [eligible adaptive programs](TlsAuthentication/Targets/Adversary.lean).
The network sees public configuration and replies, may interleave service queries, and
may request disclosure by directory index. The program is fixed before the joint draw.

## Two statements

1. The **risk theorem** constructs a single recorder and requires
   [`Security`](TlsAuthentication/Foundations.lean#L117). For every eligible program,
   the probability of fresh first-connect success without
   [agreement](TlsAuthentication/Targets/Peer.lean#L108) is at most the reference
   budget. The implementation pays the additional worst uncovered mass. The same
   bounds must hold for the older [failure event](TlsAuthentication/Experiment.lean#L165).
   This statement needs no successful-delivery premise. Its numerical bound can be vacuous.
2. The **nonvacuous theorem** requires one eligible relay satisfying
   [`Interoperates`](TlsAuthentication/Foundations.lean#L81). It must relay causally,
   use one server and never corrupt. Its probability of a raw, fully delivered first
   return of 1 must exceed the proposed total error. No matching peer or coverage
   of those returns is assumed. The conclusion is the original
   [`FullSpec`](TlsAuthentication/Targets.lean#L139), including its
   [20 obligations](TlsAuthentication/Targets.lean#L109-L130), a positive mass of
   covered honest successes with agreement, and both bounds for **every** program.

Both refer to the first successful certificate-based TLS 1.3 connect of one client.
The partner must be unique in this run and must already have received the offer, signed
the server-context input and sent the matching Finished. Check the service name, key,
offer, suite, transcript, shared secret and both application traffic secrets of the
reference replay. The client need not have delivered its final flight. The experiment
does not establish injectivity across multiple clients, mutual authentication, PSKs,
0-RTT, traffic secrecy or forward secrecy.

## What an instantiation must supply

| Binder | Exact premise |
| --- | --- |
| `v` | [Axiom's verified implementation](../../spec-framework/Implementation.lean#L62-L74), including the implementation, domain and proof of equal results and events on covered terminating specification runs. No assumption of universal termination or equality of private states. |
| `hClock`, `hCapacity` | [Clock](TlsAuthentication/Targets/Game.lean) is constant in whole seconds during a trial. [HostUse](TlsAuthentication/Targets/Environment.lean#L74) bounds the reference host grid, including setup and looping calls. |
| `hRegistry`, `hCoins` | [Enrollment and independence](TlsAuthentication/Foundations/Randomness.lean#L43-L82). A fixed sampler generates the public input, static CA ledger and credential map. Keys have public handles and private encodings. The seed, per-slot 96-byte server tapes and signing coins are jointly uniform. The client host grid is uniform and independent of enrollment and server state. |
| `hTrust` | [TrustPolicy](TlsAuthentication/Foundations/PKI.lean#L101) fixes self-signed roots, registered intermediates and a pre-issued corpus. Live credentials that Axiom's actual name matcher can use for the target must have prior independent approval. This includes any partial-wildcard matches. Revocation of relevant live credentials violates this profile. No online CA issuance oracle is modeled. |
| `hServer` | [HonestServer](TlsAuthentication/Foundations/Service.lean#L249) constrains every local service transition. Slots buffer, reject, retry or issue once. A successful sign releases the protected flight and Finished atomically. The public policy has no access to private coins. Failed exchanges and failed signatures consume the slot. Services that reveal a successful signature before abandoning the flight fall outside this hypothesis. |
| `hCost`, `hErrors` | [EndpointSize](TlsAuthentication/Foundations/Resources.lean#L91) bounds the network, key material and public routing, hello and signing circuits. [Advantages](TlsAuthentication/Foundations.lean#L18) are nonnegative rational numbers. |
| `hDelivery` | Only the nonvacuous theorem assumes the raw relay success lower bound described above. |

The sampler, server policy, trust store, actual signing function, implementation and
budgets still need real instantiations. The signing games challenge the **same** key
distribution and public input used for TLS. Instantiating these parameters with an easy
test fixture proves at most a result about that fixture.

## Eight independent game hypotheses

The [oracle player](TlsAuthentication/Foundations/Oracle.lean) is a bounded, nonuniform
adaptive circuit. It sees only the game input and previous oracle replies. Each game
defines a primitive win event or a two-sided distinguishing gap. None tests whether
a TLS client has accepted or whether a partner exists.

| Binder | Challenge |
| --- | --- |
| [`hGenerator`](TlsAuthentication/Foundations/Randomness.lean#L140) | Distinguish the two actual client DRBGs after setup from independent output bytes, preserving public failure behavior and host part counters. The distinguisher receives the auxiliary inputs for simulating the service. |
| [`hCA`](TlsAuthentication/Foundations/PKI.lean#L127) | Produce a certificate with a valid signature on new TBS bytes under a registered CA key. The challenge even discloses the service credentials, which must be separate from CA keys. |
| [`hSignature`](TlsAuthentication/Foundations/Signatures.lean#L61) | Forge a new message under an unrevealed published key with adaptive signing and disclosure. All handles for a key share one history. The verifier covers the six offered CertificateVerify schemes. |
| [`hHash`](TlsAuthentication/Foundations/Signatures.lean#L91) | Find a collision involving a fresh ClientHello random or its synthetic retry prefix under the pinned SHA-256 or SHA-384 transcript hash. With a fixed hash, a nonuniform circuit could hard-code an unrelated collision. |
| [`hExchange`](TlsAuthentication/Foundations/Channel.lean#L245) | Bound honest exchange failure or disagreement and distinguish the extracted handshake secret from uniform for X25519 and X25519MLKEM768. This is a single honest-share challenge. |
| [`hSchedule`](TlsAuthentication/Foundations/Channel.lean#L251) | Distinguish real directional traffic key, IV and Finished-key expansions from a random table indexed by label and transcript digest. |
| [`hFinished`](TlsAuthentication/Foundations/Channel.lean#L259) | Forge a Finished HMAC on a fresh digest after adaptive tag queries. |
| [`hRecord`](TlsAuthentication/Foundations/Channel.lean#L267) | Distinguish encryptions of equal-length alternatives with identical headers or produce a fresh tag-valid record under a chosen sequence number. Exact replay at the original number is excluded. |

## What remains conjectural

The [proposed arithmetic](TlsAuthentication/Foundations.lean#L31-L75) is part of the target.
It charges for certificate-edge selection, both hash cutoffs, session and share guesses,
directions, verification attempts and server-random collisions. A separately
[metered draw tail](TlsAuthentication/Foundations/Meter.lean) accounts for long setup
and handshake draws. A short host seed alone does not bound
[blinding retries](../../spec/signature/ecdsa/EcdsaDraws.lean#L86-L103).
The [uncovered term](TlsAuthentication/Foundations.lean#L63) is the maximum, over
programs, of the mass of divergence or out-of-domain runs. No probability is
conditioned on success or coverage.

The [proposed ceilings](TlsAuthentication/Foundations/Resources.lean#L105) give each
primitive reduction at most `n^4` circuit description units and `n^2` queries. These
ceilings and probability factors have **no proof yet**. In particular, reductions
must account for simulation of real and hybrid paths, variable-time verification,
repeated public shares, active network behavior and all extraction costs. If the
primitive games are insufficient or the factors fail, give a counterexample or
isolate the additional premise. Do not assume the corresponding TLS risk bound.

## Proof assignments

Work from [Conditional.lean](TlsAuthentication/Conditional.lean). Keep the public
statement fixed while attacking each proof. Use `import TlsAuthentication.Foundations`
for independent proof files. Importing the admitted conclusion into a purported proof
would propagate `sorryAx`.

| Open theorem | Task |
| --- | --- |
| [`model`](TlsAuthentication/Conditional.lean#L29) | Derive the circuit class, host marginal, private history invariant and both projections from the operational model. |
| [`recording`](TlsAuthentication/Conditional.lean#L39) | Construct the erasable recorder and recover the unique checked execution, actual draws, clock and BIO streams. Start with the existing [driver theorem](TlsAuthentication/MissingFlight.lean#L98). |
| [`authorization`](TlsAuthentication/Conditional.lean#L46) | Follow the actual path validator back to the ledger, including aliases and randomized verification, or extract a new CA-signed input. |
| [`signature`](TlsAuthentication/Conditional.lean#L59) | Simulate signing and corruption and extract the accepted fresh input. The [RSA-PSS equation](TlsAuthentication/Obligations.lean#L38) is only one scheme. |
| [`transcript`](TlsAuthentication/Conditional.lean#L73) | Handle normal and retry encodings and the [upstream omission](../../spec/tls/Messages/KeyExchange.lean#L84-L88). A fresh signature on a mismatched transcript needs its own argument. |
| [`session`](TlsAuthentication/Conditional.lean#L91) | Reduce old-message failures, altered signatures, replay, ambiguity and Finished mismatch to the channel and transcript games. |
| [`compose`](TlsAuthentication/Conditional.lean#L110) | Derive the two reference and implementation bounds and a covered agreement witness from the raw relay probability. |
| [Risk](TlsAuthentication/Conditional.lean#L127) and [full theorem](TlsAuthentication/Conditional.lean#L157) | Instantiate the seven subproofs and apply the relay implication. Check dependencies transitively. |

## Check on ffmain

From `security-proofs/tls-authentication`, run

```sh
lake build
lake env leanchecker --fresh --verbose TlsAuthentication
lake build +TlsAuthentication.Conditional:olean
```

The first two commands check the root that excludes the unfinished module.
[Checks](TlsAuthentication/Checks.lean) audits the new definitions for dependencies
outside `propext`, `Classical.choice` and `Quot.sound`. The last command currently
reports nine expected warnings. Inspect the admitted results separately with

```lean
import TlsAuthentication.Conditional
open TlsAuthentication.Conditional
#check @axiom_tls_server_authentication
#print axioms axiom_tls_authentication_risk
#print axioms axiom_tls_server_authentication
```

Both lists must lose `sorryAx` before these results can be reported as proved.
