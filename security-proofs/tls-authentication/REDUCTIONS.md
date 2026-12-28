# Where the four authentication proofs stand

**All four universal statements are still open.** Their types in [Conditional.lean](TlsAuthentication/Conditional.lean#L28-L94) are unchanged. Each proof has one admission. The default package checks the deductions below independently of that module. The final theorem in the open module depends on `sorryAx`.

The distinction that matters is who chooses the program and when. A proof can examine a completed run to identify a certificate, a signature, or two different transcripts. A primitive security bound applies to a single eligible program fixed before the challenged sample is drawn. That program sees only its game's inputs and prior replies. Its instructions must fit the [original work and round limits](TlsAuthentication/Foundations/Oracle.lean#L30-L53). Independent advice can be fixed only as allowed by the sampling proof.

[`complete_of_compilers`](TlsAuthentication/CircuitComposition.lean#L62-L68) checks a route to the original completion predicate for the actual recorder. It takes an existence witness and a builder of [four explicit circuit obligations](TlsAuthentication/CircuitComposition.lean#L25-L41) for every qualifying instance. The builder may use that instance's evidence. The proof reuses the same signing construction for signature and transcript, derives the CA result from the evaluated answer, and passes all four results into the existing composition proof. Neither the witness nor the general builder is supplied by this implication.

## Authorization

* [`recover_cut`](TlsAuthentication/Foundations/AuthGeneralCut.lean#L153) uses the initial read-key installation and the complete input records through Certificate. This allows fragmented messages and a final record containing bytes after Certificate.
* [`uniform_denied`](TlsAuthentication/Foundations/AuthGeneralUniform.lean#L180) starts from one denied successful capture. For the same program, CA input wires and independent advice, every supported sample gives the same successful run and the same capture. A common offset below 16,384 identifies an output satisfying the CA game's predicate. The proof does not assume a second successful run.
* [`Compiled.covers`](TlsAuthentication/Foundations/CompiledPolicy.lean#L23-L42) converts a zero-query circuit evaluating that answer on the required inputs into the original coverage claim.

The function selecting a schedule uses classical choice. No work bound follows from its existence. For the remaining inputs the [earlier sparse-table and probability tests](TlsAuthentication/Foundations/ReplayResidual.lean#L45-L58) are both insufficient, and the new proof still needs an eligible implementation or a different reduction.

## Signatures

[The adaptive order proof](TlsAuthentication/Foundations/SignGeneralSchedule.lean#L106) treats the slot tape as sampled before the game. The next slot can depend on prior uses. [The dialogue proof](TlsAuthentication/Foundations/SignGeneralDialogue.lean) accounts for failures, disclosure, stopping and padding. [`policy_eq` and `policy_final`](TlsAuthentication/Foundations/SignGeneralPolicy.lean#L58) establish one function of the round and observable wires at fixed independent advice. It produces the required next request and final payload for the actual recorder.

[The circuit interface](TlsAuthentication/Foundations/CompiledPolicy.lean#L48-L71) requires a bounded player implementing that function on the inputs reached in the game. The original signature theorem quantifies over other recorders as well. For that route, inclusion of their required samples in the actual recorder's required samples must also be proved. The original unrestricted coverage alternative remains available.

## Transcript binding

[Setup erasure](TlsAuthentication/Foundations/SetupErasure.lean#L184) gives the same generator state after completed setup and a minimum charge of 116. [`captured_draws`](TlsAuthentication/Foundations/DrawPath.lean#L93) recovers the legal sequence of real requests and the remaining metered budget. [`Served.test`](TlsAuthentication/Foundations/DrawOracle.lean#L99) justifies the game result along an emitted path. [`real_gap`](TlsAuthentication/Foundations/DrawReal.lean#L67) removes replacement-tape contents from the real side for every adaptive player. [The fixed sequence player](TlsAuthentication/Foundations/DrawScript.lean#L48) charges each instruction. It requires a common sequence of moves.

A stronger result holds for the **first** draw. Fix an eligible network program. The [first connect position](TlsAuthentication/Foundations/DrawPart.lean#L137) follows from the schedule and passive API replies. [Swapping host rows](TlsAuthentication/Foundations/DrawSwap.lean#L64) moves its random bytes to row one, preserving setup and the joint law. The swap depends on enrollment and service state and is its own inverse. It does not condition on acceptance. [All record-faithful captures agree on the first offer](TlsAuthentication/Foundations/DrawFlight.lean#L24).

Consequently, for every such fixed program and a preselected list of 32-byte strings, [`captured_list`](TlsAuthentication/Foundations/DrawBound.lean#L25) bounds the probability of a capture whose first random is listed by

> list length / 2²⁵⁶ + generator advantage.

This requires constant auxiliary input width and a listed comparison circuit within budget. There is no multiplier for the number of possible connect positions. The quantifier over programs is outside the probability. [`captured_detector`](TlsAuthentication/Foundations/DrawBound.lean#L65) also handles a readout depending on the auxiliary input when it rejects failure and the ideal nonce cases are paid for. These results do not show that every signed omission can be detected this way. The remaining [adaptive testers](TlsAuthentication/Foundations/DrawCases.lean#L53-L68) and the signature reduction still need construction.

## Session agreement

[`session_game_cases`](TlsAuthentication/Foundations/SessionGeneralExchange.lean#L129) classifies every captured divergence using the actual signing slot and the client's checked execution. At least one of the following holds.

1. A pair of distinct transcript inputs has equal challenged digests. The proof includes retry and the cut before Finished.
2. The specified exchange fails for the client's recorded key-share coins and the issuing slot's initial tape.
3. The client verifies Finished for a different digest with the same derived Finished key.

[`session_event_bound`](TlsAuthentication/Foundations/SessionGeneralExchange.lean#L156) bounds the original event by the probability of these cases plus the original slot-collision term. [The session proof](TlsAuthentication/Foundations/CompiledPolicy.lean#L93) also pays for the first-nonce cases above. In the remaining cases the actual keys and coins have not been replaced by the primitive games' uniform challenges. The missing proof must justify those distribution changes and the corresponding bounded players.

## A limit of direct replay

[The resource conditions](TlsAuthentication/Foundations/Resources.lean#L176-L186) include `24 * q.draws ≤ q.work`. For any player emitting one instruction per recorded request, [`Emits.necessary`](TlsAuthentication/Foundations/DrawCapacity.lean#L69) proves

> 48 × (number of requests + 1) + 24 × requested bytes ≤ work.

The 48 covers both instruction halves and the final readout is charged once. [`draw_allowance`](TlsAuthentication/Foundations/DrawCapacity.lean#L89) keeps a given environment's deployment and work fixed and sets only the draw limit to `work / 24`. The resulting environment permits an abstract list of one-byte requests under the scalar meter even after charging 116 for setup. No eligible player can emit that whole list.

This rules out a derivation from the two scalar budgets alone. There is no proof that an actual handshake makes those requests. A tighter bound on reachable traces, a less expensive simulation, or a different reduction could still suffice. The result supplies no counterexample to TLS authentication.

## Checking the boundary

Run `lake build` from this package. [The checks](TlsAuthentication/Checks.lean) reject unexpected axioms in the registered deductions. The separate command `lake build +TlsAuthentication.Conditional:olean` builds the open module and reports four admissions. To see the dependency of the headline theorem, check the following in Lean.

```lean
import TlsAuthentication.Conditional
open TlsAuthentication
#print axioms Foundations.Generator.transport_bound
#print axioms Foundations.Origins.session_event_bound
#print axioms Conditional.complete_of_compilers
#print axioms Conditional.axiom_tls_server_authentication
```

The private implementation-equivalence proof is assumed in this project. These checks concern the reference client and the stated transfer interface.
