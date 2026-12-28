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

## A bound across all network schedules

Fix a list of at most 2³⁸ strings of 32 bytes each before the experiment.
In the one-slot example, assume that issuer and service public keys
are distinct for each seed and that the stated generator game holds.
[The checked bound](TlsAuthentication/Witness/NonceSecurity.lean#L96-L119) is

> Pr[there exists a network program and a recorder with a capture whose first
> ClientHello random is on the list] ≤ list length / 2²⁵⁶ + 2⁻⁶⁴.

For a single prescribed value the bound is 2⁻²⁵⁶ + 2⁻⁶⁴. The probability
is taken over the original deployment. There is no conditioning on acceptance.
The proof is independent of the other seven games and the implementation.

[Every recorded draw](TlsAuthentication/Witness/NonceSecurity.lean#L64-L85)
agrees with the first draw after setup. On this site the draw consumes
no new host bytes, so the [same request in part one](TlsAuthentication/Witness/FirstNonce.lean)
works even when the actual first connect happens later. The auxiliary input
always takes 15,885 bits. [One charged player](TlsAuthentication/Foundations/GeneratorMatch.lean)
compares the success flag and the full response. On the ideal tape, a hit
requires the independent uniform nonce to belong to the same list.
[The game transfer](TlsAuthentication/Foundations/FirstNonceBound.lean#L27-L65)
adds the generator advantage once.

A mismatch between a client and a server could occur on many different
nonces. The bound above only covers outcomes with a nonce on the fixed list.
It does not establish that all mismatches have this form.

[The general first-draw result](REDUCTIONS.md#transcript-binding) also covers deployments whose first public draw consumes host bytes. It fixes the network program before measuring probability and allows the position of its first connect to vary across samples.

## What is left to prove

[The unchanged completion predicate](TlsAuthentication/Contract.lean#L165-L175) requires an instance and assurance for **every** qualifying resource vector, set of bounds and relay for the same deployment and implementation. [The concrete specialization](TlsAuthentication/Witness/AllInputs.lean#L78) has this exact conclusion. Its arguments still require proofs.

1. **Deployment.** [DeploymentInputs](TlsAuthentication/Witness/ConcreteDeployment.lean#L29-L44) lists a public-key sampling bound, a [local certificate draw budget](TlsAuthentication/Witness/UniformCapacityCertificate.lean#L67), routing, signing and exchange circuit costs, the implementation domain, and bounds on long prefixes and divergence. The [instance equivalence](TlsAuthentication/Witness/ConcreteDeployment.lean#L59) applies only after these inputs are supplied.
2. **Primitive security.** The [eight games](TlsAuthentication/Witness/ConditionalSite.lean#L29-L51) remain explicit computational hypotheses for that deployment. Their numerical calibration is illustrative.
3. **Four replay constructions** remain in [ProofWork](TlsAuthentication/Witness/FirstConnect.lean#L35-L39), the site specialization of [Replays](TlsAuthentication/ReplayBounds.lean#L21-L29). No field assumes a bound on a TLS failure probability. Each simulation must still fit the original game budget, and its behavior must be proved on the relevant samples.

| Component | Checked result | Missing construction |
| --- | --- | --- |
| CA authorization | [Path induction](TlsAuthentication/Foundations/PathLedger.lean) and [BER decoding](TlsAuthentication/Foundations/ReadAlias.lean) work without a canonical ledger. Given the body wires, [one zero-query player per offset](TlsAuthentication/Foundations/Extract.lean) uses at most 54 extra bits and no new gates. [Averaging](TlsAuthentication/Foundations/SampledAuthority.lean) and a union over 16,384 offsets charge the CA advantage and one overrun. | Supply a charged player for the [unissued certificate cases](AUTHORIZATION.md) left after the sparse circuit and enrollment mass tests. A full body replay also suffices. |
| Signature | [Adaptive reads of distinct signing slots preserve the joint law](TlsAuthentication/Foundations/SignOrderAdaptive.lean#L169). [Log replay](TlsAuthentication/Foundations/SignatureTrace.lean#L108) derives oracle state and freshness from the actual log and copied payload. [Small cases](TlsAuthentication/Foundations/SignatureResidual.lean) are automatic. | Construct one charged player per remaining program and independent advice. Its queries and output must work across all relevant enrollments and coins. |
| Transcript | [The actual generator path and both replies](TlsAuthentication/Foundations/GeneratorCapture.lean) are recovered. [Two hash charges](TlsAuthentication/Foundations/NonceCover.lean) can each cover a list of exceptions or an eligible hash player. | Supply the [same tester](TlsAuthentication/Foundations/OmissionPrograms.lean#L57) on both sides. Cover all ideal positives after fixing the sample and suffix. |
| Session | [The product law](TlsAuthentication/Foundations/SessionProduct.lean) supplies independent challenges. [The integrity player](TlsAuthentication/Foundations/SessionBridgeSwap.lean) is compiled from the privacy player at equal cost on compatible queries. [TLS record and Finished checks](TlsAuthentication/Foundations/SessionBridge.lean) suffice with fresh copied outputs. | For each [remaining program](TlsAuthentication/Foundations/SelectiveSession.lean#L86), construct the tester and cover its ideal positives by the hash or channel branches. Prove the exchange, schedule, privacy and Finished transitions and costs. |

[The selective composition](TlsAuthentication/Selective.lean#L44-L84) proves the original
assurance from these smaller constructions. The earlier replay assumptions
imply these requirements. Both approaches leave program construction open.

The [size assumptions](TlsAuthentication/Foundations/Resources.lean#L118-L185) bound individual algorithms and inputs. The [budget lemma](TlsAuthentication/Foundations/BudgetEdge.lean) proves that the authorization and signature hypotheses permit exactly the simulation floor with no additional reserve. It does not prove a lower bound on the size of an optimized replay. The [four open statements](TlsAuthentication/Conditional.lean#L28-L94) have their original hypotheses.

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
