# First-connect server authentication

The [checked contract](TlsAuthentication/Contract.lean) proves how to assemble the claim. The [open module](TlsAuthentication/Conditional.lean) has four admitted proofs. A concrete instance for the target deployment remains outstanding. Neither the admissions nor an assertion of deployment existence are imported by the default package.

The [deployment construction](WITNESS.md) proves that one candidate enrollment rule is inconsistent with the trust policy, gives a conditional alternative and identifies security bounds required of every possible witness.

## What completion means

Fix the deployment `d`, service plan `plan`, enrollment sampler `en` and verified implementation `v`. This fixes the client, the server, the population, the network class and the implementation domain before the security claim. The [completion goal](TlsAuthentication/Contract.lean#L165-L186) requires **both** of the following.

1. [`Realizable d plan en v`](TlsAuthentication/Contract.lean#L65-L70) requires resources, primitive bounds and an actual eligible relay satisfying every field of [`Instance`](TlsAuthentication/Contract.lean#L51-L63) for those same inputs. No proof of this existential is admitted.
2. For every qualifying choice, a recorder must satisfy [`Assurance`](TlsAuthentication/Foundations.lean). This includes [all twenty obligations](TlsAuthentication/Targets.lean#L109-L130), both reference and implementation risk bounds, a quantitative success lower bound and one supported tape on which both clients produce the same accepting observation and the recorded reference flight agrees with a unique prior server session.

The [risk event](TlsAuthentication/Targets/Peer.lean) is fresh first acceptance without agreement with exactly one matching session. The bound applies separately to each eligible adaptive program. It is a probability over all draws, including failures. It gives no bound on the fraction of accepted sessions that are bad, and makes no claim about secrecy, mutual authentication or injectivity across different clients.

The implementation carries Axiom’s original [fixed-run contract](../../spec-framework/Implementation.lean#L62-L74). Its private memory is never equated to a Lean state. Both clients have the same observations on covered runs. The private witness comes from the reference. The price includes the worst probability of reference divergence or a run outside the implementation domain. To make a claim for an actual binary, use its implementation, equivalence proof and real declared domain for `v`.

## Nonvacuity checks

The fixed targets are a total risk bound **at most 2⁻³² per experiment** and raw delivered reference success **strictly above 99%** for one [causal, single-session, no-corruption relay](TlsAuthentication/Targets/Environment.lean#L42-L57). These are engineering choices for this profile. They are independent of measured success and do not follow from a TLS standard.

Write R for the probability of [raw success](TlsAuthentication/Foundations.lean#L89-L93), G for [covered, delivered agreement](TlsAuthentication/Foundations.lean#L94-L100) and B for the total price. The checked implications have different inputs.

- [`covered_success`](TlsAuthentication/Assembly.lean#L297) uses nonnegative prices, B ≤ 2⁻³² and raw delivery alone. It produces a fresh supported run with a real successful connect and identical observations on the two clients. No recorder, security result or external primitive hardness claim is needed.
- [`delivery_loss`](TlsAuthentication/Assembly.lean#L70) uses reference risk and coverage. It proves R ≤ G + B. Consequently [`assure`](TlsAuthentication/Assembly.lean#L323) establishes G > 0.99 − 2⁻³², plus an explicit agreeing run.
- [`Complete.shared`](TlsAuthentication/Contract.lean#L181) extracts a successful shared witness from completion. A theorem quantified only over admissible instances would allow an empty class. The existential conjunct prevents that shortcut.

## Deployment assumptions

[Environment](TlsAuthentication/Contract.lean#L21-L34) records the time, host capacity, registration, independent tapes, enrollment, framing, trust, service behavior and resource evidence. These are external facts to establish for the chosen system.

| Boundary | Required evidence and checked consequences |
|---|---|
| Enrollment | The nonuniform circuit is chosen before the draw. [RandomizedEnrollment](TlsAuthentication/Foundations/Enrollment.lean) fixes policy metadata and requires a live target and populated roots on every supported tape. Each preselected service or issuer key can occur anywhere in the corresponding snapshot with probability at most 2⁻¹²⁸. Moving a key to a different handle cannot circumvent this. The guarantee averages over enrollment. It does not apply after conditioning on one fixed server key or a fixed production root store. |
| Trust | [TrustPolicy](TlsAuthentication/Foundations/PKI.lean) requires rooted issuance, key separation, an independent approval ledger, matcher compatibility on the issued population and restrictions on revocation. Actual CA approval and the intended hostname policy need evidence independent of client acceptance. No online issuance is modeled. |
| Server | [Send and Emit](TlsAuthentication/Foundations/Service.lean) require a single-use slot, matching SNI and credential, and an atomic successful signing, Finished and protected response. A successful signature that is released and then abandoned lies outside this model. [Local behavior](TlsAuthentication/Foundations/ServerLocal.lean) and [both log projections](TlsAuthentication/Foundations/Projection.lean) are proved from the transition rules. |
| Client framing | [FramingSafe](TlsAuthentication/Foundations/Framing.lean) charges every group, share, signature scheme and hostname byte and requires the first ClientHello to fit a single 16 KiB record. The proof covers the real builder and [first write](TlsAuthentication/Foundations/Framing.lean#L341), accepts profiles with at most two advertised groups and nine schemes, and rejects the 65,536-byte audit example. Retry and full recorder correctness remain separate tasks. |
| Population and network | [Population](TlsAuthentication/Foundations/Population.lean) proves the host-law projection, exact circuit class, bounded depth and observed feed cap. [Traffic](TlsAuthentication/Foundations/Traffic.lean) charges at least 24 description bits per packet byte across every adaptive branch. [Adequate](TlsAuthentication/Foundations/Resources.lean) requires at least 2²⁴ bits of network program capacity and 64 rounds, plus host, material, routing, signing and local exchange circuit evidence. |

## Primitive hypotheses and cost

The eight [games](TlsAuthentication/Contract.lean#L35-L49) use a common simulator description ceiling `q.work`. Their query counts have separate meanings. Every player pays for the final answer. A zero-query challenge still exposes the specified public input.

| Game | Oracle calls | Scope |
|---|---:|---|
| [Generator](TlsAuthentication/Foundations/Randomness.lean) | `q.draws` | Real setup, state and stopping behavior, with a separate replacement tape of `q.draws` bytes. |
| [CA integrity](TlsAuthentication/Foundations/PKI.lean) | 0 | A new verified TBS under a registered issuer, with TLS credentials and the preissued corpus available. |
| [Server signature](TlsAuthentication/Foundations/Signatures.lean) | Network rounds | Adaptive signing and disclosure on published handles. A previously signed message remains old even with a different signature. |
| [Transcript hash](TlsAuthentication/Foundations/Signatures.lean) | 1 | A fresh 32-byte challenge in an ordinary or synthetic retry prefix. |
| [Key exchange](TlsAuthentication/Foundations/Channel.lean) | 0 | One honest pair, agreement failure and indistinguishability of the extracted non-PSK handshake secret. |
| [Key schedule](TlsAuthentication/Foundations/Channel.lean) | 16 | A table indexed by role and transcript digest. |
| [Finished](TlsAuthentication/Foundations/Channel.lean) | 1 | One honest tag query and a final fresh HMAC test. |
| [Records](TlsAuthentication/Foundations/Channel.lean) | 16 | Per key and IV, both left/right privacy and fresh authenticated ciphertext integrity. The terminal candidate is limited to the original TLS ciphertext maximum plus its header. [Every successful opening](TlsAuthentication/Foundations/RecordOpening.lean) at a permitted sequence number qualifies as tag-valid. |

The CA and signature games count deterministic verification **or** a successful trace of the actual draw-aware verifier. This strengthens the primitive assumptions. It avoids silently replacing a draw-aware success with a Boolean success. Lean proves [CertificateVerify extraction](TlsAuthentication/Foundations/Signatures.lean) and [the path-edge implication](TlsAuthentication/Foundations/PKI.lean#L177-L218). The latter still needs a proof selecting an unissued edge and recovering its original encoding within budget.

The simulation budget no longer implies a quadratic number of record queries. The [same limit of 16](TlsAuthentication/Foundations/Service.lean#L174-L184) applies to the honest server's encrypted flight after fragmentation. [Increasing the simulator budget](TlsAuthentication/Foundations/Resources.lean) cannot add seals. Adversarial input and unsuccessful opens are accounted for separately. Each reduction must prove that its actual oracle calls and circuit description fit the specified ceilings. The local exchange circuit premise covers deterministic sampling on both honest and hostile inputs, including ML-KEM rejection sampling. The [draw meter](TlsAuthentication/Foundations/Meter.lean) does not bound all deterministic work.

Let s be the number of slots, k the initial share-position bound and t the network work divided by 24, rounded down, plus one. Let O and U be the actual worst overrun and uncovered probabilities. The [price](TlsAuthentication/Foundations.lean#L35-L87) expands to

```text
B = 32768 CA + 2 signature + 2 generator + 4 hash
  + 12 s (k+1) [exchange + schedule + 2 t (finished + record)]
  + s² / 2²⁵⁶ + 5 O + U
```

[Calibration](TlsAuthentication/Calibration.lean) checks four slots, two initial share positions, 2²⁴ network description bits, 64 rounds, 2⁴⁰ endpoint units, 2⁵⁶ simulator units and 2¹⁶ draw units. For hypothetical primitive errors of 2⁻⁶⁴ each and O = U = 2⁻⁵⁰, B is about 2.18 × 10⁻¹¹, below one tenth of the risk limit. This checks arithmetic only. The costs, actual game prices and relay success for a concrete deployment remain unproved.

## Remaining proofs

[The four reductions](REDUCTIONS.md) explain the checked execution and probability results, the circuit work still required, and the scope of the draw-budget lower bound.

[`remaining_of_cuts`](TlsAuthentication/Cuts.lean#L110) supplies the same six fields from alternative construction and support conditions. [Their scope and limitations](REDUCTIONS.md#what-the-new-proofs-remove) include the bound on full-input lookups and the first differing record in the accepted flight.

The [checked deductions](TlsAuthentication/Contract.lean#L141-L186) use the six fields of [Remaining](TlsAuthentication/Contract.lean#L83-L124). [Server provenance](TlsAuthentication/Provenance.lean) and [client recording](TlsAuthentication/Foundations/FullRecording.lean#L61-L75) are proved. The four original statements in [Conditional.lean](TlsAuthentication/Conditional.lean#L28-L133) still depend on admissions. [Recorder independence](TlsAuthentication/Foundations/RecordingIndependent.lean#L55) transfers all four reductions to any recorder meeting the contract. The checked [replay theorem](TlsAuthentication/ReplayBounds.lean) shows how to discharge their quantitative conclusions for the actual recorder. The original four construction requirements have no advantage parameter. The [selective composition](TlsAuthentication/Selective.lean#L44-L84) uses the same games and error vector to avoid some simulations. `programs_of_replays` proves that the earlier construction still suffices. `complete_of_programs` requires a witness plus a builder for every qualifying instance.

1. **Authorization** can use [per-offset circuits or pooled certificate lists](AUTHORIZATION.md). A count or a circuit for the remaining dense, varied inputs is still required.
2. **Signature authentication** uses [the size and mass tests](TlsAuthentication/Foundations/SignatureOrder.lean#L63). A [schedule chosen from previously used slots](TlsAuthentication/Foundations/SignOrderAdaptive.lean#L169) preserves the joint law of the tapes. [The log theorem](TlsAuthentication/Foundations/SignatureTrace.lean#L108) derives actual oracle replies and the two history projections. It requires the program to issue the corresponding requests and copy the payload. [The player has been constructed](TlsAuthentication/Foundations/SignSynthesis.lean#L41). Proving that its total cost fits in the general case remains open.
3. **Transcript binding** reuses the signature proof for the actual recorder. [A one-query detector](TlsAuthentication/Foundations/DrawDictionaryCost.lean#L43) also handles sparse tables with varying auxiliary lengths. In general a [tester](TlsAuthentication/Foundations/OmissionPrograms.lean#L57) must cover metered signed omissions on the real tape and yield at most two paid nonce cases on the ideal tape. The proof transfers the bound to any valid recorder.
4. **Session agreement** can use [a list test or the original hybrid argument](TlsAuthentication/Foundations/SelectiveSession.lean). The [joint law](TlsAuthentication/Foundations/SessionProduct.lean) and [integrity player](TlsAuthentication/Foundations/SessionBridge.lean) are constructed. [Negotiated exchange failures](TlsAuthentication/Foundations/ShareCasesNegotiated.lean#L121) are bounded on the independent generator tape. The tester, channel choices, transitions on supported inputs and fresh copied outputs still need proof.

The checked route is sufficient. An alternative proof of any original statement may avoid that route. In particular, the four constructions must still be derived under the original work limit. [The boundary case](TlsAuthentication/Foundations/BudgetEdge.lean) keeps the same deployment and the same CA and signature bounds at exactly the simulation floor. A proof that bills the entire floor and adds an extra bit cannot work uniformly. This does not rule out more efficient circuits.

The generic [assembly proof](TlsAuthentication/Assembly.lean#L207) and [deployment composition](TlsAuthentication/Assembly.lean#L245) are complete. They do not validate the proposed reduction constants by themselves.

## Reproduce

Run in this package with its pinned toolchain.

```sh
lake build
lake env leanchecker --fresh --verbose TlsAuthentication
lake build +TlsAuthentication.Conditional:olean
```

The default [regression checks](TlsAuthentication/Checks.lean) reject imports of the open module and unexpected dependencies in checked theorems. The separate build currently emits four admission warnings. Compare the checked and open layers in Lean.

```lean
import TlsAuthentication
import TlsAuthentication.Conditional
open TlsAuthentication TlsAuthentication.Conditional
#print axioms compose
#print axioms recording
#print axioms security_of_replays
#print axioms complete_of_replays
#print axioms security_of_programs
#print axioms complete_of_programs
#print axioms full_from_six
#print axioms complete_of_proofs
#print axioms Instance.connect
#print axioms Calibration.feasible_arithmetic
#print axioms axiom_tls_server_authentication
#print axioms complete_if_realizable
```

The last two depend on `sorryAx`. No external binary or deployment certificate is bundled.
