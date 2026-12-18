# What the eight computational assumptions buy

**The deployment witness remains open.** The eight security bounds are explicit hypotheses. The strongest site-specific result is [`Example.realizable`](TlsAuthentication/Witness/Example.lean#L189-L197). It uses a concrete signing CA, a direct-flight responder with a public front end, the original client and a five-round relay. In addition to the games it still needs a key-counting bound, a separated backup derivation and proofs about execution. No proof here establishes that one real implementation and front end satisfy all of those premises.

[Client acceptance](CLIENT-ACCEPTANCE.md) instantiates the front end. The driver proof derives the ClientHello, server response and two `connect` results from local facts about setup, the generator and X25519. The kernel checks these facts for both issuer branches, which establishes positive delivery probability. Universal execution and the 99% delivery goal remain open.

## What the theorem quantifies over

The [contract](TlsAuthentication/Contract.lean#L51-L70) fixes the deployment, service plan, enrollment and verified implementation first. Only resources, advantages and an eligible relay are existential. The [eight games](TlsAuthentication/Witness/ConditionalSite.lean#L29-L51) are generator security, CA integrity, signature security, transcript hashing, key exchange, key scheduling, Finished and record protection. Lean proves equivalence to the original `Primitives` at the [illustrative calibration](TlsAuthentication/Calibration.lean#L15-L21). Each game gets error 2⁻⁶⁴ and a description budget of 2⁵⁶ bits, with its own call limits. The contract permits other calibrations.

With the remaining premises supplied, [`non_game_fields`](TlsAuthentication/Witness/Deployment.lean#L56-L74) proves the environment, numerical budget and raw delivery together. [`shared_without_games`](TlsAuthentication/Witness/Deployment.lean#L77-L87) gives a supported successful reference run and the identical implementation view without appealing to any game. The [equivalence](TlsAuthentication/Witness/Deployment.lean#L90-L95) between an instance and the eight bounds is for **this specific** program, resource vector and error vector, under the same premises. It does not discharge them.

## What Lean now constructs

- **Enrollment.** [The example CA](TlsAuthentication/Witness/Example.lean#L32-L153) uses a 248-byte Ed25519 root and a 274-byte Ed25519 leaf. For every enrollment seed, the decoded leaf matches the DNS name `example.com` and is in date at the modeled time, 2026-01-01 UTC. [Issuance](TlsAuthentication/Witness/Issuance.lean#L78-L142) signs the actual DER bodies. [Public-key decoding](TlsAuthentication/Witness/Spki.lean) and [DER lengths](TlsAuthentication/Witness/DerWidth.lean) are proved uniformly over the actual keys. Zero-filled samples occur only in the size calculation and in template fields overwritten before signing.
- **Joint policy witness.** [`enrollment_exists`](TlsAuthentication/Witness/Example.lean#L164-L180) proves registration, independent tapes, randomized enrollment and trust simultaneously for every responder under one [preimage bound](TlsAuthentication/Witness/KeySampling.lean#L20-L26). The primary CA uses the first 32 enrollment bytes. It switches to a different key on collision with the service key. The [counting proof](TlsAuthentication/Witness/KeySampling.lean#L157-L181) needs no dispersion bound on the backup. Its two-seed fallback demonstrates existence for this counting and policy claim only. An exposed fixed private key would be unsafe for a deployed CA.
- **Server.** [The responder](TlsAuthentication/Witness/Flight.lean#L203-L267) parses a selected offer, runs X25519, signs CertificateVerify, computes Finished, seals AES-128-GCM records and logs its private actions. [The response proof](TlsAuthentication/Witness/Flight.lean#L457-L500) uses local selection and formatting conditions. [The length proof](TlsAuthentication/Witness/FlightSize.lean#L136-L161) reduces the reply width to 213 bytes plus the three public message body lengths.
- **Client and relay.** The [successful ClientHello construction](TlsAuthentication/Witness/Widths.lean#L150-L186) with the requested session ID length gives 186 bytes and a 191-byte record. Lean checks both [memory BIO operations](TlsAuthentication/Witness/Bio.lean). Given the actual local client steps and front-end conditions, [the relay proof](TlsAuthentication/Witness/Progress.lean#L152-L200) derives a successful log on ordinary tapes. The reserved HelloRetryRequest random has [exact probability 2⁻²⁵⁶](TlsAuthentication/Witness/Progress.lean#L25-L59). The strict 99% threshold uses the original law, including failures.
- **Resource accounting.** [Setup](TlsAuthentication/Witness/HostUse.lean) needs at most 192 host random bytes for these anchors. [Meter replay](TlsAuthentication/Witness/SetupMeter.lean) reproduces the setup RNG and charges 116 units. The [remaining draw event](TlsAuthentication/Witness/Residual.lean#L24-L55) is a logged handshake prefix above 65,420 units. Under full coverage of completed runs, [uncovered mass equals reference divergence](TlsAuthentication/Witness/Scope.lean#L57-L89).

## What still needs a proof

| Input | Remaining work |
| --- | --- |
| [`PreimageBound`](TlsAuthentication/Witness/KeySampling.lean#L20-L26) and backup | Show that every public key has at most 2¹²⁷ input seeds under the actual Ed25519 derivation, or prove the required enrollment bounds another way. Supply a separated backup appropriate to the chosen CA. This counting claim remains unproved even with the signature hypothesis in scope. |
| [`ClientSteps`](TlsAuthentication/Witness/ConditionalSite.lean#L56-L69) | Establish the [setup, three draw transitions and nonzero X25519 result](TlsAuthentication/Witness/DriverExecution.lean#L71-L81) for every supported nonreserved tape. [Driver execution](TlsAuthentication/Witness/DriverExecution.lean#L82-L136) and [the reduction to ClientSteps](TlsAuthentication/Witness/ClientSteps.lean#L55-L74) then suffice. Lean [proves the resulting steps](TlsAuthentication/Witness/ConcreteAcceptance.lean#L64-L80) for two families. |
| [Execution costs](TlsAuthentication/Witness/ConditionalSite.lean#L87-L101) | Prove the 256-byte random cap for each reachable connect. Exhibit bounded circuits for routing, signing and key exchange. |
| [Domain and losses](TlsAuthentication/Witness/Residual.lean#L73-L85) | Supply the actual implementation certificate and show it covers completed reference runs. Bound both the long-prefix and divergence probabilities by 2⁻⁵⁰ for every eligible network program. These are sufficient targets for this construction. |

## Why the eight games alone cannot justify an arbitrary deployment

1. [`Example.revoked_site`](TlsAuthentication/Witness/Example.lean#L199-L208) changes only the CA record to revoke this in-date leaf at the evaluation time. The eight bounds transfer unchanged, while no budget or relay can satisfy the revised trust policy. [`only_trust_changes`](TlsAuthentication/Witness/Ledger.lean#L122-L150) transports all other instance fields from a valid original instance. This is a statement about information visible to the games.
2. [`Scope.same_implementation`](TlsAuthentication/Witness/Scope.lean#L24-L56) keeps the same executable and restricts the correctness certificate to call lists without connect. Such a certificate is allowed by [the upstream interface](../../spec-framework/Implementation.lean#L62-L74). The games remain unchanged and no successful log can be covered. This restricted certificate is used only in the counterexample.

Both are conditional separations. Neither establishes inconsistency for a specific unrevoked deployment with a sufficiently broad verification domain. Even a complete deployment witness would leave the [six authentication reductions](TlsAuthentication/Contract.lean#L83-L124) separate.

## Reproduce on the pinned toolchain

From `security-proofs/tls-authentication` run

```sh
lake build
lake env leanchecker --fresh --verbose TlsAuthentication
```

The default [regression checks](TlsAuthentication/Checks.lean) reject unexpected axiom dependencies on the main declarations. The separate admitted `Conditional.lean` remains outside the root import. For a direct inspection use

```lean
import TlsAuthentication
open TlsAuthentication.Witness.Site
#print Direct.Eight
#print Direct.ClientSteps
#print Direct.Execution
#check Example.realizable
#print axioms Example.realizable
#print axioms Example.enrollment_exists
#print axioms Direct.shared_without_games
#print axioms Example.revoked_site
```
