# First-connect TLS authentication on the pinned Lean client

**The honest relay succeeds with probability exactly 1 − 2⁻²⁵⁶. Authentication against arbitrary eligible network programs remains conditional.** These statements concern the initial connection in the [one-slot deployment](WITNESS.md). Axiom's [reference specification](../../spec/Spec.lean) and [correctness interface](../../spec-framework/Implementation.lean) are unchanged.

## Reading the result

| Question | What Lean establishes |
| --- | --- |
| Does the real Lean client accept the constructed flight? | [Yes, for every supported tape except the reserved server random](TlsAuthentication/Witness/AllInputs.lean#L18-L33). The original calls, certificate event, Finished check and comparison of both installed application secrets are part of the [acceptance predicate](TlsAuthentication/Witness/ClientRun.lean#L60-L66). |
| Where does the exception come from? | [The selected responder stays silent](TlsAuthentication/Witness/ExactDelivery.lean) on the HelloRetryRequest random. The original reference run still terminates. One of the 2²⁵⁶ equally likely server random values has that property. |
| What transfers to an implementation? | [Exact observable delivery](TlsAuthentication/Witness/RelayTransfer.lean#L84-L103) under a supplied verification certificate and its domain on the actual relay calls. [Both issuer branches](TlsAuthentication/Witness/AllInputs.lean#L49-L66) have a supported, fresh successful view common to both clients. The proof has no access to the implementation’s private state. |
| What about hostile traffic? | [The checked assembly](TlsAuthentication/ReplayBounds.lean#L25-L73) derives the original security statements from explicit unfinished obligations. A peer can choose the final ServerHello bytes. The honest exception rate gives no probability estimate for that event under attack. |
| Is Axiom’s WASM binary covered? | No binary certificate is available in this checkout. Instantiation needs the actual implementation, its correctness proof and its coverage conditions. |

The exact delivery proof uses [all required RNG transitions](TlsAuthentication/Witness/UniformRng.lean) and [nonzero exchange for all pairs of honest scalar inputs](TlsAuthentication/Witness/HonestExchange.lean#L110). Its [explicit backup keys](TlsAuthentication/Witness/DriverKeys.lean) are public test fixtures. No secrecy or computational hardness claim follows from the fixture calculation.

## What the driver proof establishes

[The recording theorem](TlsAuthentication/Foundations/FullRecording.lean#L61-L75) covers every supported deployment satisfying the original clock and framing hypotheses. One fixed annotation follows the reference client through pauses, input, output, and resumed handshakes. At a successful connection it recovers the protocol trace, the contents of the records and the installed application secrets. [The certificate size bound](TlsAuthentication/Foundations/AnnotateLimit.lean) follows from the actual parser. The [annotation](TlsAuthentication/Foundations/Causal.lean) uses classical choice on a canonical copy of the consumed inputs. [Replay determinism](TlsAuthentication/Foundations/ReplayClient.lean) holds even if the two hosts disagree outside the measured grid.

## What is left to prove

[The unchanged completion predicate](TlsAuthentication/Contract.lean#L165-L175) requires an instance and assurance for **every** qualifying resource vector, set of bounds and relay for the same deployment and implementation. [The concrete specialization](TlsAuthentication/Witness/AllInputs.lean#L78) has this exact conclusion. Its arguments still require proofs.

1. **Deployment.** [DeploymentInputs](TlsAuthentication/Witness/ConcreteDeployment.lean#L29-L44) lists a public-key sampling bound, a [local certificate draw budget](TlsAuthentication/Witness/UniformCapacityCertificate.lean#L67), routing, signing and exchange circuit costs, the implementation domain, and bounds on long prefixes and divergence. The [instance equivalence](TlsAuthentication/Witness/ConcreteDeployment.lean#L59) applies only after these inputs are supplied.
2. **Primitive security.** The [eight games](TlsAuthentication/Witness/ConditionalSite.lean#L29-L51) remain explicit computational hypotheses for that deployment. Their numerical calibration is illustrative.
3. **Four replay constructions** remain in [ProofWork](TlsAuthentication/Witness/FirstConnect.lean#L35-L39), the site specialization of [Replays](TlsAuthentication/ReplayBounds.lean#L21-L29). No field assumes a bound on a TLS failure probability. Each simulation must still fit the original game budget, and its behavior must be proved on the relevant samples.

| Component | Checked result | Missing construction |
| --- | --- | --- |
| CA authorization | [Path induction](TlsAuthentication/Foundations/PathLedger.lean) and [BER decoding](TlsAuthentication/Foundations/ReadAlias.lean) work without a canonical ledger. Given the body wires, [one zero-query player per offset](TlsAuthentication/Foundations/Extract.lean) uses at most 54 extra bits and no new gates. [Averaging](TlsAuthentication/Foundations/SampledAuthority.lean) and a union over 16,384 offsets charge the CA advantage and one overrun. | Supply a charged player for the [unissued certificate cases](AUTHORIZATION.md) left after the sparse circuit and enrollment mass tests. A full body replay also suffices. |
| Signature | [The game sees only the credentials and in-range signing coins](TlsAuthentication/Foundations/QueryCongruence.lean). [Averaging](TlsAuthentication/Foundations/SampledSignature.lean) preserves the signing bound over independently fixed server ephemerals and host bytes. | Construct the adaptive query sequence, prove its log projections, and copy the exact key handle, message, scheme and signature. In the general model the service indexes coins by slot while the game consumes them in query order. |
| Transcript | [The first completed offer uses the first public draw](TlsAuthentication/Foundations/AlignRandom.lean). [A signed omission gives distinct inputs to one digest](TlsAuthentication/Foundations/AlignOmission.lean), including on retry. [The metered case](TlsAuthentication/Foundations/OmissionReduction.lean#L66-L98) costs at most one generator plus one hash advantage given replay. | Implement the generator test and a one-query player whose three outputs agree with the simulated trace on the ideal tape. |
| Session | [Duplicate server randoms and uniqueness](TlsAuthentication/Foundations/OriginsSession.lean) are accounted for. [The session reduction](TlsAuthentication/Foundations/SessionReduction.lean) derives the price from the original six relevant games and pointwise simulation requirements. | Build the joint experiment and costed players. Prove that the ideal generator case is covered by the two hash cases and the indexed channel cases, then verify the [exchange and schedule](TlsAuthentication/Foundations/SessionChannel.lean) and [record and Finished](TlsAuthentication/Foundations/SessionTerminal.lean) transitions. |

The [size assumptions](TlsAuthentication/Foundations/Resources.lean#L118-L185) bound individual algorithms and inputs. The [budget lemma](TlsAuthentication/Foundations/BudgetEdge.lean) proves that the authorization and signature hypotheses permit exactly the simulation floor with no additional reserve. It does not prove a lower bound on the size of an optimized replay. The [four open statements](TlsAuthentication/Conditional.lean#L27-L87) have their original hypotheses.

At the illustrative calibration, [assurance_of_work](TlsAuthentication/Witness/FirstConnect.lean#L59-L75) gives risk at most 2⁻³² per eligible program and a lower bound of **1 − 2⁻²⁵⁶ − total risk budget** on covered, agreeing delivery. Both conclusions require the outstanding inputs above. The unconditioned raw delivery result requires none of those games or reductions.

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

The final command intentionally builds the separate open proof file with four admissions. [Default checks](TlsAuthentication/Checks.lean) exclude that module and reject unexpected axioms. [Optional checks](CheckDriver.lean) cover the concrete results. A clean axiom check verifies a conditional implication. It does not supply a value for any of its hypotheses.
