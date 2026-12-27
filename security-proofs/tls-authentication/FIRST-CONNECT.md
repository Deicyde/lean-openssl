# First-connect TLS authentication on the pinned Lean client

**The honest relay succeeds with probability exactly 1 − 2⁻²⁵⁶. Authentication against arbitrary eligible network programs remains conditional.** These statements concern the initial connection in the [one-slot deployment](WITNESS.md). Axiom's [reference specification](../../spec/Spec.lean) and [correctness interface](../../spec-framework/Implementation.lean) are unchanged.

## Reading the result

| Question | What Lean establishes |
| --- | --- |
| Does the real Lean client accept the constructed flight? | [Yes, for every supported tape except the reserved server random](TlsAuthentication/Witness/AllInputs.lean#L18-L33). The original calls, certificate event, Finished check and comparison of both installed application secrets are part of the [acceptance predicate](TlsAuthentication/Witness/ClientRun.lean#L60-L66). |
| Where does the exception come from? | [The selected responder stays silent](TlsAuthentication/Witness/ExactDelivery.lean) on the HelloRetryRequest random. The original reference run still terminates. One of the 2²⁵⁶ equally likely server random values has that property. |
| What transfers to an implementation? | [Exact observable delivery](TlsAuthentication/Witness/RelayTransfer.lean#L84-L103) under a supplied verification certificate and its domain on the actual relay calls. [Both issuer branches](TlsAuthentication/Witness/AllInputs.lean#L49-L66) have a supported, fresh successful view common to both clients. The proof has no access to the implementation’s private state. |
| What about hostile traffic? | [The checked assembly](TlsAuthentication/Witness/FirstConnect.lean#L54-L105) derives the original security statements from explicit unfinished obligations. A peer can choose the final ServerHello bytes. The honest exception rate gives no probability estimate for that event under attack. |
| Is Axiom’s WASM binary covered? | No binary certificate is available in this checkout. Instantiation needs the actual implementation, its correctness proof and its coverage conditions. |

The exact delivery proof uses [all required RNG transitions](TlsAuthentication/Witness/UniformRng.lean) and [nonzero exchange for all pairs of honest scalar inputs](TlsAuthentication/Witness/HonestExchange.lean#L110). Its [explicit backup keys](TlsAuthentication/Witness/DriverKeys.lean) are public test fixtures. No secrecy or computational hardness claim follows from the fixture calculation.

## What is left to prove

[The unchanged completion predicate](TlsAuthentication/Contract.lean#L165-L175) requires an instance and assurance for **every** qualifying resource vector, set of bounds and relay for the same deployment and implementation. [The concrete specialization](TlsAuthentication/Witness/AllInputs.lean#L78) has this exact conclusion. Its arguments still require proofs.

1. **Deployment.** [DeploymentInputs](TlsAuthentication/Witness/ConcreteDeployment.lean#L29-L44) lists a public-key sampling bound, a [local certificate draw budget](TlsAuthentication/Witness/UniformCapacityCertificate.lean#L67), routing, signing and exchange circuit costs, the implementation domain, and bounds on long prefixes and divergence. The [instance equivalence](TlsAuthentication/Witness/ConcreteDeployment.lean#L59) applies only after these inputs are supplied.
2. **Primitive security.** The [eight games](TlsAuthentication/Witness/ConditionalSite.lean#L29-L51) remain explicit computational hypotheses for that deployment. Their numerical calibration is illustrative.
3. **Recording.** [The protocol trace determines the checked flight](TlsAuthentication/Foundations/CaptureTrace.lean), including retry and optional CertificateRequest. [Erasure, time, uniqueness and capture](TlsAuthentication/Foundations/CaptureProof.lean#L103) reduce to a local invariant for the actual connect loop. Preservation across pauses and record boundaries, exact consumed and emitted bytes, and final key installation still need that invariant.
4. **Two simulator constructions and two probability bounds.** [ProofWork](TlsAuthentication/Witness/FirstConnect.lean#L32-L48) lists them for a fixed recorder. They are unfinished reductions. The table below gives the proven steps and their remaining premises.

| Component | Checked result | Missing step |
| --- | --- | --- |
| Server history | [Every issued flight has a unique slot and the recorded key exchange](TlsAuthentication/Provenance.lean). [A recorded signature has an actual signing operation and a complete issued flight](TlsAuthentication/Foundations/OriginsSigning.lean#L148). | The original server-origins obligation is closed. |
| CA authorization | [Backward induction over the accepted path](TlsAuthentication/Foundations/PathLedger.lean) gives an approved key or an unissued signed input under a registered issuer. [The example ledger is canonical](TlsAuthentication/Witness/LedgerCanonical.lean). The incoming outer encoding may differ. [Guessing one original byte offset](TlsAuthentication/Foundations/PathBound.lean) costs at most 16,384 times the CA advantage plus one overrun allowance. | Build the eligible zero-query circuits, including the length bound and replay of the actual client. A mathematical witness in the received bytes alone does not establish the circuit size. |
| Client signature | [The captured scheme has a valid game tag](TlsAuthentication/Foundations/SignatureTag.lean#L192). [The game reduction](TlsAuthentication/Foundations/SignatureBound.lean) covers even signed inputs whose internal and wire transcripts differ. | Build the bounded adaptive simulation that reproduces the signing and disclosure log projections and copies the client's exact input and signature. |
| Transcript | [A captured transcript binds iff the final ServerHello random differs from the retry value](TlsAuthentication/Foundations/CaptureBinding.lean#L200). [The reduction](TlsAuthentication/Foundations/TranscriptBound.lean) charges unauthorized keys and new messages separately. | Bound the metered exceptional case with an authorized key and an earlier signature on the actual input. The remaining allowance is the generator advantage plus twice the hash advantage. |
| Peer session | [Agreement and uniqueness](TlsAuthentication/Foundations/OriginsSession.lean) follow from matching signed flight data and the exchange inputs, outside the [duplicate-random term](TlsAuthentication/Foundations/OriginsCollision.lean). | Bound disagreement on those data for previously signed inputs. The exchange, key schedule, Finished and record reductions are still needed. |

At the illustrative calibration, [assurance_of_work](TlsAuthentication/Witness/FirstConnect.lean#L74-L91) gives risk at most 2⁻³² per eligible program and a lower bound of **1 − 2⁻²⁵⁶ − total risk budget** on covered, agreeing delivery. Both conclusions require the outstanding inputs above. The unconditioned raw delivery result requires none of those games or reductions.

## Reproduction

Run from `security-proofs/tls-authentication` with the repository's pinned toolchain.

```sh
lake build
lake env leanchecker --fresh --verbose TlsAuthentication
lake build +TlsAuthentication.Witness.AllInputs:olean +TlsAuthentication.Witness.ConcreteAcceptance:olean
lake env lean CheckDriver.lean
lake env leanchecker --fresh --verbose TlsAuthentication.Witness.AllInputs
lake build +TlsAuthentication.Conditional:olean
```

The final command intentionally builds the separate open proof file with five admissions. [Default checks](TlsAuthentication/Checks.lean) exclude that module and reject unexpected axioms. [Optional checks](CheckDriver.lean) cover the concrete results. A clean axiom check verifies a conditional implication. It does not supply a value for any of its hypotheses.
