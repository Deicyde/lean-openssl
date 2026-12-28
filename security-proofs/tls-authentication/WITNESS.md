# A one-slot deployment for the TLS authentication contract

**The complete existence claim remains open.** The [original goal](TlsAuthentication/Contract.lean#L51-L70) needs one actual deployment, sampler, service plan and verified implementation that satisfy all the conditions together. This package proves a partial construction, excludes one enrollment scheme and derives necessary security bounds for every possible witness. It leaves the original contract and Axiom's spec unchanged.

See [the eight-game construction](EIGHT-GAMES.md) for the concrete certificates, the direct-flight responder, the remaining execution conditions and two conditional separation results. The example now has [exact raw delivery probability 1 − 2⁻²⁵⁶](FIRST-CONNECT.md). The sections below describe the more general construction.

## One enrollment scheme is impossible

In the [proposed site](TlsAuthentication/Witness/Site.lean), the first 32 enrollment bytes supply the issuer's randomness. The last 32 supply the service's Ed25519 seed. The 64 bytes are uniform.

Suppose the root always uses the Ed25519 public key derived directly from the first half. The all-zero enrollment seed has positive weight. Both halves then give the same key. [TrustPolicy](TlsAuthentication/Foundations/PKI.lean#L233-L243) requires every issuer key to differ from every directory key on **every supported draw**. A root that fails to decode also fails that requirement. A small probability of collision cannot be charged to the risk budget.

[`direct_not_realizable`](TlsAuthentication/Witness/Separation.lean) proves this contradiction for any responder and verified implementation in that family. It concerns the enrollment rule. It says nothing about whether an attacker can break TLS.

[Selection](TlsAuthentication/Witness/Selection.lean) gives an alternative. Given two issuer candidates with distinct public keys on each issuer seed, use the first unless it coincides with the service key. Then use the second. Lean proves key separation. It also proves the enrollment mass bound given correct binding to the decoded keys and at most 2¹²⁷ issuer seeds per public key per candidate. The [concrete example](TlsAuthentication/Witness/Example.lean) discharges the template checks. A [sharper count](TlsAuthentication/Witness/KeySampling.lean) needs a bound only on the primary key derivation. That bound remains open.

The Boolean comparison is packaged with a proof that it equals the byte comparison for every input. This keeps kernel replay from expanding the full Ed25519 computation while comparing expressions. The definition has a checked body, and `conflicts_iff` exposes its exact meaning.

## What already has a witness

The [profile](TlsAuthentication/Witness/Site.lean) fixes a single direct flight for `example.com`, one X25519 share, Ed25519, one service slot, a fixed clock and the calibrated network class. The TLS client and the interpretation of adversary circuits are the original ones. The CA encoder and responder functions remain parameters.

| Checked result | Exact scope |
| --- | --- |
| [Uniform byte tapes](TlsAuthentication/Witness/Uniform.lean) and [host grid](TlsAuthentication/Witness/Grid.lean) | A finite law on all 64 enrollment bytes, 96 service bytes and 65 × 256 host bytes. The grid is independent of the enrollment and initial service state. Theorems cover the specified grid. Actual use staying within it is separate. |
| [Populated experiment](TlsAuthentication/Witness/Construction.lean) | Every combination of those tapes has positive weight and an active credential that can sign every message. Axiom's TLS verifier accepts the signature. This result has no certificate validity, security or successful connection premise. |
| [Signing](TlsAuthentication/Witness/Signing.lean) | Ed25519 key derivation, lookup, signing, the ordinary and draw-aware verification paths, and a well-sized CertificateVerify for allowed inputs. Correctness alone gives no unforgeability bound. |
| [Inventory](TlsAuthentication/Witness/Certificates.lean) and [dispersion](TlsAuthentication/Witness/Dispersion.lean) | Local checks on a self-signed root and one leaf suffice for registration and the trust policy. Deterministic key preimage bounds imply the required probability caps. The checks and preimage bounds are hypotheses. |
| [Server](TlsAuthentication/Witness/Responder.lean) | Buffering, one-use transitions, credential ownership and preservation. An actual selected response still has to satisfy the flight specification. |
| [Concrete relay](TlsAuthentication/Witness/Relay.lean) and [interoperation](TlsAuthentication/Witness/Interoperation.lean) | A five-round circuit fits the work budget under explicit width bounds. With honest local responses and the stated public opening shapes, delivery follows on completed runs. Raw success has exactly the unconditional probability of a four-call successful reference log. |
| [Costs and losses](TlsAuthentication/Witness/Bounds.lean) | The fixed dimensions and risk arithmetic fit. The maximum-over-programs bound follows from separate per-program bounds on overrun and uncovered executions. |

## Sufficient conditions in the general construction

[`Site.Checks`](TlsAuthentication/Witness/Construction.lean) gives the inputs for the general route. The [example](EIGHT-GAMES.md) proves several of them and narrows the tasks that remain. [`instance_of_checks`](TlsAuthentication/Witness/Construction.lean) assembles the original `Instance`. [`realizable_of_checks`](TlsAuthentication/Witness/Construction.lean) supplies the resources, advantages and relay. [`shared_run_of_checks`](TlsAuthentication/Witness/Construction.lean) derives a successful covered run of both endpoints from the same inputs.

1. Supply real issuer and responder functions. Prove the decoded inventory, key separation and dispersion, and each selected response's parser, key exchange, TLS messages, protected records and log.
2. Prove the host request cap on every supported adaptive run. Bound the exposed material and exhibit the routing, signing and key exchange circuits.
3. Take the [eight games](TlsAuthentication/Contract.lean#L35-L49) as explicit assumptions at the chosen resource limits. The example route targets 2⁻⁶⁴ per game at 2⁵⁶ description bits. These values are sufficient choices. Other witnesses can allocate risk differently.
4. Supply the actual verified implementation and its domain. Bound both exceptional probabilities by 2⁻⁵⁰ per eligible program for this route. Equivalence on covered runs alone gives no such mass estimate.
5. Establish the fixed widths and public openings and prove raw delivery above 99% on the original law. [The example discharges these obligations](TlsAuthentication/Witness/UniformDelivery.lean#L58).

The [necessary bounds](TlsAuthentication/Witness/Necessary.lean) apply even to a different choice of deployment or budget. Every `Realizable` witness entails a fresh-prefix transcript collision probability at most 2⁻³⁴ under the explicit uniform 32-byte challenge for every eligible player with 2³⁰ description bits and at most one query. It also entails Finished and record security at 2⁻⁵⁷ with one and sixteen queries respectively. These are consequences a witness would prove. They are not established bounds on the algorithms.

The [six authentication tasks](TlsAuthentication/Contract.lean#L83-L124) are separate from the deployment witness. [Provenance](TlsAuthentication/Provenance.lean) and [client recording](TlsAuthentication/Foundations/FullRecording.lean) are proved. [Four tasks remain](FIRST-CONNECT.md). The default package excludes the admitted proofs in `Conditional.lean`.

## Reproduce

From `security-proofs/tls-authentication` in the pinned checkout, run the following commands.

```sh
lake build
lake env leanchecker --fresh --verbose TlsAuthentication
```

The [regression checks](TlsAuthentication/Checks.lean) reject unexpected axioms on the main results. Inspect the distinction between unconditional and conditional declarations with Lean.

```lean
import TlsAuthentication
open TlsAuthentication.Witness
#print axioms Site.populated
#check Site.direct_not_realizable
#check Site.select_separates
#print Site.Checks
#check Site.realizable_of_checks
#check hash_bytes_required
#check channel_required
```
