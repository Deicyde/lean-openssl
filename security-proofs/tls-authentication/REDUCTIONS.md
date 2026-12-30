# Where the four authentication proofs stand

**All four universal statements are still open.** Their types in [Conditional.lean](TlsAuthentication/Conditional.lean#L28-L133) are unchanged. There are four admissions. The private `signing_work` construction is shared by signature and transcript binding. The default package checks the deductions below independently of that module. The final theorem in the open module depends on `sorryAx`.

The distinction that matters is who chooses the program and when. A proof can examine a completed run to identify a certificate, a signature, or two different transcripts. A primitive security bound applies to a single eligible program fixed before the challenged sample is drawn. That program sees only its game's inputs and prior replies. Its instructions must fit the [original work and round limits](TlsAuthentication/Foundations/Oracle.lean#L30-L53). Independent advice can be fixed only as allowed by the sampling proof.

[`complete_of_compilers`](TlsAuthentication/CircuitComposition.lean#L62-L68) checks a route to the original completion predicate for the actual recorder. It takes an existence witness and a builder of [four explicit circuit obligations](TlsAuthentication/CircuitComposition.lean#L25-L41) for every qualifying instance. The builder may use that instance's evidence. The proof reuses the same signing construction for signature and transcript, derives the CA result from the evaluated answer, and passes all four results into the existing composition proof. Neither the witness nor the general builder is supplied by this implication.

## Replaying the server with the endpoint circuits

[The uniformity proof](TlsAuthentication/Foundations/CaGateUniform.lean) selects four programs once, before either the network program or the draw. Each fits the endpoint allowance. The [new service step](TlsAuthentication/Foundations/CaGateStep.lean) takes the slot count, public input, credentials, a slot, its two tape segments and the arriving packet. The only information it needs about the service plan at runtime is the slot count.

* [The directive reader](TlsAuthentication/Foundations/CaGateDirective.lean) recovers the omitted verification key from the public certificate and grant directory. It works when several entries resolve to the same key.
* [The exchange and hello programs](TlsAuthentication/Foundations/CaGateIssue.lean) use the selected share and the actual random tape. They prepare the signature request and the function that builds the reply from its answer. A failed exchange or a reserved random value generates no signing request.
* [The signing circuit](TlsAuthentication/Foundations/CaGateSigner.lean) handles each supported signature algorithm, the actual credential, messages of at most 146 bytes and the exact slot coins. The step proof includes failed signing, rejected requests and inactive slots.

[Induction over the adaptive execution](TlsAuthentication/Foundations/CaGatePath.lean) recovers the accepted Certificate body on every relevant run. [The field theorem](TlsAuthentication/Foundations/CaGateFields.lean) transfers that equality to every input used to measure a certificate position. When the same challenge has several preimages, only the proof picks a supporting run. The reader receives the ordinary CA challenge.

### Charging the circuit calls

Write n for the endpoint allowance. [An inlined call](TlsAuthentication/Foundations/CaGateStack.lean) adds two NAND gates to recreate the constant wires, then runs the endpoint with its inputs drawn from any designated caller registers. All previous registers remain available. [The operand bound](TlsAuthentication/Foundations/CaGateCharge.lean) charges at most three times the original operand cost plus n/8, for caller programs of at most 6n gates and input addresses at most 6n. A later call pays for its own references to the result.

[The combined price](TlsAuthentication/Foundations/CaGateCalls.lean) allows up to 16 such calls of size at most n plus other gates whose operand encodings cost at most 3n. Their total operand cost is at most 53n. [The last 12n](TlsAuthentication/Foundations/CaGateAnswer.lean) suffice for two adaptive reads per output bit, the header, output addresses and the second instruction half, even for a 16,384-byte output. This gives a sufficient condition within the original 65n minimum work budget. A program with more calls can instead use its measured cost directly.

[The remaining authorization task](TlsAuthentication/Foundations/CaGateReduction.lean) is to supply the wiring and decisions on each part of a layout. The replay still runs the pinned client, including the protected-record processing. No bound has been proved for compiling that whole computation, for finding the input registers across varying message lengths, or for the number of inlined calls required on arbitrary attacks. The 16-call estimate places no new restriction on the deployment or attacker.

### Compiling the first server request

[The packet proof](TlsAuthentication/Foundations/CaFeedPacket.lean) reads the little-endian byte wires used by the network program. It covers a request count larger than the packet's capacity. [The compiled call](TlsAuthentication/Foundations/CaFeedRound.lean) reads the public prefix of the CA challenge, evaluates that network round, supplies the empty slot's header and passes the computed bytes directly into the service router. Only the public input width, destination and transmitted packet length are fixed within a part. All packet contents still come from the challenged execution.

[The decision theorem](TlsAuthentication/Foundations/CaFeedRoute.lean) gives one router for all programs and enrollments. When the opening network command is a server request to a live slot, its compiled output is exactly the prescribed directive and decodes back to it. The two programs together cost at most 25n/4 in gate operands. [Both tag bits](TlsAuthentication/Foundations/CaFeedRead.lean) can be read at fixed addresses. The proof checks that the bits used from a variable-length answer are actually present.

[The player theorem](TlsAuthentication/Foundations/CaFeedPlayer.lean) charges a part of a certificate position to the original CA game if each relevant output bit follows from two adaptive reads. Those reads may use any challenge bit, the first network round's internal registers, or emitted directive bits. When more work is needed, the two calls leave room for 14 further endpoint calls in the sufficient bound above. This result requires the first command itself to target the service. It gives no construction yet for arbitrary command sequences, changing packet boundaries or the complete client computation.

## Pricing the certificate and transcript programs

[The composition proof](TlsAuthentication/Foundations/GenHashAssembly.lean) checks the implication from the following constructions to the original six tasks, the original risk threshold and the completion predicate. It preserves the eight game premises, the deployment conditions and the supplied implementation interface. The construction proofs for arbitrary attackers are still missing. Neither the implication nor a successful build of the default target establishes the headline theorem.

### Authorization by field position

The [raw reader](TlsAuthentication/Foundations/CaBinRaw.lean) recovers the certificate vectors using their TLS length headers and skips the extensions. It does not have to select an issuer or run path building. The path proof identifies a winning vector among the returned values. The [BER argument](TlsAuthentication/Foundations/CaBinMinBer.lean) includes indefinite lengths. A [successful X.509 decode](TlsAuthentication/Foundations/CaBinMin.lean) needs at least 40 bytes. A 16,384-byte Certificate body spends four bytes on its outer framing and at least 45 bytes on each entry. Thus even with empty extension blocks there are at most 364 entries.

* [Sorting by decreasing length](TlsAuthentication/Foundations/CaBinRank.lean) retains duplicates. At zero-based position i the maximum size is ⌊16,380 / (i + 1)⌋ − 5. For example the first two bounds are 16,375 and 8,185. Each of the 364 positions gets 45 programs, for a total of 16,380.
* [Grouping by powers of two](TlsAuthentication/Foundations/CaBinCount.lean) preserves wire order inside each class. The first five classes are empty by the parser proof. [The remaining 921 positions](TlsAuthentication/Foundations/CaBinCompact.lean) can each use 17 programs, for a total of 15,657.

[The program for a position](TlsAuthentication/Foundations/CaBinMass.lean) still has to recover the protected plaintext and compute its field from the original CA input within the game budget. Splitting the winning inputs into parts is free because all the programs are charged. [A violation](TlsAuthentication/Foundations/CaBinReduction.lean) would force an expensive position in **both** layouts for the same attacker and fixed advice. At every split of that position one part would have mass above the CA error and defeat every funded shared circuit and adaptive read allocation.

### Signing by counting

A [per-seed comparison](TlsAuthentication/Foundations/SignCountCover.lean) is equivalent to the old fixed-advice simulation allowing an injective rearrangement of signing tapes. For each seed compare distinct qualifying blocks against the blocks won by a single eligible player. [The aggregate calculation](TlsAuthentication/Foundations/SignCountWins.lean) instead counts distinct pairs consisting of a seed and its whole signing tape. The sampler gives these pairs equal weight.

[The exact criterion](TlsAuthentication/Foundations/SignCountGoal.lean) for the original signature implication, uniformly in the signature error, is that some one eligible player has enough wins to cover every attacker's ordinary fresh-message probability after allowing the original worst overrun. Both sides are scaled to the number of seed and tape pairs. The maximizing player exists because the masses are bounded integers. The existence of a maximum gives no lower bound on its value. [The comparison for the other fresh-message branch](TlsAuthentication/Foundations/SignCountAggregate.lean) uses only its metered samples. These bounds are used separately.

### Computing the transcript fields

In each fixed section the public configuration and draw suffix agree. [Replay](TlsAuthentication/Foundations/GenHashQuestion.lean) connects that section to the actual client. [The ClientHello encoding](TlsAuthentication/Foundations/GenHashHello.lean) is constant before byte 6 and from byte 38 onward. Only the intervening 32 bytes come from the nonce challenge. [The first query](TlsAuthentication/Foundations/GenHashFixed.lean) therefore uses no logic gates. Its output addresses, payload and unused half still consume work.

The [remaining two outputs](TlsAuthentication/Foundations/GenHashRound.lean) have separate circuit and width budgets. [The probability argument](TlsAuthentication/Foundations/GenHashAgreement.lean) applies to both signed omissions and session digest comparisons. It still needs the two final fields, an affordable decision on the generator replies, and the channel programs for session agreement. For larger draw limits, reproducing fresh-share retries can also require a separate proof.

## Running the client from the signing game's inputs

[The next query](TlsAuthentication/Foundations/SignObsInput.lean#L51-L102) is a concrete function of the public packet and earlier oracle replies. The network program and independent advice stay fixed. [The decoder](TlsAuthentication/Foundations/SignRunPublic.lean) reads the configuration, key directory and certificates. [The simulator](TlsAuthentication/Foundations/SignObsPlan.lean) reconstructs server replies with the public service plan, fixed ephemeral tape and oracle answers. It runs the pinned client on a host reconstructed from the public time and the fixed grid of bytes. It receives no completed execution, server state or secret signing coins.

[For every prefix](TlsAuthentication/Foundations/SignObsExecute.lean#L93), Lean proves termination on the relevant executions, agreement with the reference client log up to that point and the same next oracle action. The proof includes retries, failures, early stops and padding. If two directory entries resolve to the same key, the simulator may use the first. After the final reply it has the **entire** reference log. [The terminal decoder](TlsAuthentication/Foundations/DriverDecode.lean#L102) runs without the proof-level recorder. It reconstructs the [draws across library calls](TlsAuthentication/Foundations/DriverDrawAnswers.lean), rebuilds [both ClientHello messages when there is a retry](TlsAuthentication/Foundations/DriverRetry.lean), reads the [clear server messages](TlsAuthentication/Foundations/DriverClear.lean), runs [the original ServerHello handler](TlsAuthentication/Foundations/DriverSession.lean) and parses [the protected records](TlsAuthentication/Foundations/DriverProtected.lean). [The output proof](TlsAuthentication/Foundations/SignObsOutput.lean#L61) checks the key, scheme, signed message and signature bytes against the proof-level capture. It includes the client's sentinel convention for its transcript.

[The whole-cell result](TlsAuthentication/Foundations/SignObsFull.lean#L33) connects these functions to the original signing construction. [The probability result](TlsAuthentication/Foundations/SignObsReduction.lean#L76) handles both fresh-message branches. Failure forces a difficult bit of these particular replay functions for **every** funded allocation on one minimal family. [The price proof](TlsAuthentication/Foundations/SignObsPrice.lean#L71) permits 24,000 shared NAND gates per half and five adaptive wire reads per bit for all admissible deployments, rising to 2⁴⁰ gates and 30 reads at calibration. No index is required on idle queries and no digest is required on disclosure or idle queries. [The compiler](TlsAuthentication/Foundations/SignObsCompile.lean) and [probability proof](TlsAuthentication/Foundations/SignObsMass.lean) use one player for the whole family. Proving that the replay always fits remains open.

[One concrete circuit](TlsAuthentication/Foundations/SignLinear.lean#L32) shares the original program's NAND gates across passive client commands up to a selected client or disclosure instruction. It requires a common public width and fixed reply lengths at each earlier position. [At calibration](TlsAuthentication/Foundations/SignLinearBound.lean#L54) the selected instruction costs at most 2³⁴ description bits. [The signature reader](TlsAuthentication/Foundations/SignPacketHeader.lean) locates CertificateVerify using the preceding length field when it has access to the reassembled plaintext and knows the Certificate offset. The new reader below removes the hypothesis that the Certificate offset is known. Producing the plaintext within the signing player's budget is a separate step.

### Finding the accepted signature in a variable-length flight

[The terminal reader](TlsAuthentication/Foundations/SignLocateGeneral.lean) starts with a common gate program whose outputs expose the reassembled, decrypted handshake bytes on each supported execution. The signing game does not give the player those bytes. Its simulation must recover them from the live oracle input. Once that computation is supplied, the following steps are proved.

1. [Read the first two frame lengths](TlsAuthentication/Foundations/SignLocatePair.lean) and distinguish CertificateRequest from Certificate by the handshake type. The two body lengths sum to less than 2²⁵. When a request is present, [read the third header](TlsAuthentication/Foundations/SignLocateThird.lean) at that sum plus eight bytes. Include the appropriate headers and add the third length only on the request path. The resulting [26-bit address](TlsAuthentication/Foundations/SignLocateAddress.lean) points at CertificateVerify.
2. [Read the algorithm, signature length and signature](TlsAuthentication/Foundations/SignLocateResult.lean). The signature length is bounded by 2,048 bytes. The low length byte of the following Finished message supplies [the digest width](TlsAuthentication/Foundations/SignLocateFinished.lean). The accepted verification vector has exactly the width of the negotiated hash.
3. [Shift the stream](TlsAuthentication/Foundations/SignLocateShift.lean) to the Certificate header. Each layer uses one address bit to choose whether to skip a power of two bytes. [The complete Certificate body](TlsAuthentication/Foundations/SignLocateAlign.lean) and [the exact DER leaf](TlsAuthentication/Foundations/SignLocateDER.lean) then have fixed wire addresses on all rows where each byte exists. The proof keeps the received encoding.
4. [The public lookup](TlsAuthentication/Foundations/SignLocateKey.lean) selects the first published directory slot with the leaf key. The slot may differ from the policy's index. The key is the same. [The digest equality](TlsAuthentication/Foundations/SignLocateDigest.lean) uses the client's transcript, including retry processing and the client's treatment of the last ServerHello. Both equalities hold without assuming the separate transcript binding result.

The upper bound for the added reader is 94,751,863,272 NAND gates. [The price proof](TlsAuthentication/Foundations/SignLocateGeneral.lean) charges 32,784,144,692,112 description bits at an endpoint size of 2⁴⁰. These bounds are proved symbolically. They do not describe a materialized netlist.

[The calibrated answer](TlsAuthentication/Foundations/SignLocateAnswer.lean) reserves 677 × 2⁴⁰ description bits for the initial computation, at most 31 × 2⁴⁰ for locating the signature and aligning the certificate, and 997 × 2⁴⁰ for the remaining work in each answer half. Including the 64 queries, all address charges and the output decisions, the total allowance used is 71,954,633,426,697,881 out of 72,057,594,037,927,936 units. The arithmetic is checked separately from the existence of programs meeting the individual limits.

[The signing reduction](TlsAuthentication/Foundations/SignLocateReduction.lean) applies this reader in both signing cases. [The composition](TlsAuthentication/Foundations/SignLocateAssembly.lean) keeps the remaining hypotheses explicit. The unproved work includes recovering the protected handshake plaintext, computing the lookup and digest within their charges, and handling arbitrary adaptive queries. A deployment with one active certificate index can [omit the lookup computation](TlsAuthentication/Foundations/SignLocateAlias.lean). No restriction on active indices was added to the contract.

### Reusing a network round for a signing query

A network round can call the client, request a server operation or disclose a credential. The signing player must send the corresponding oracle instruction even when different samples at that position take different branches. [The dispatch proof](TlsAuthentication/Foundations/SignStageMove.lean) keeps the network's own directory index on a disclosure, including when several entries identify the same key. It sends an idle instruction for a client operation or an absent frame.

[The reachability proof](TlsAuthentication/Foundations/SignStageReach.lean) uses the bytes supplied to the memory BIO and the successful connect to show that every supported run reaches the first two network frames. A service or disclosure contact forces at least three. [The first frame](TlsAuthentication/Foundations/SignStageRoute.lean) runs on the signing player's initial input. At later frames the histories can differ.

* [The input projection](TlsAuthentication/Foundations/SignStagePrefix.lean) proves that the two tapes share the public encoding and that it contains at least 763 bits on supported inputs. [The second frame](TlsAuthentication/Foundations/SignStageAlign.lean) can therefore recover its control and index when the gate operands and those output fields only reference this prefix. The packet output addresses are unrestricted.
* [Each disclosure](TlsAuthentication/Foundations/SignStageAfter.lean) appends the same payload to both tapes, with one extra success bit on the oracle side. For an initial sequence of disclosures, [the alignment proof](TlsAuthentication/Foundations/SignStageAlign.lean) computes the shift at each accessed position. When the shifts agree across samples, the widths of the fields may still vary. [Binary search](TlsAuthentication/Foundations/SignStageSearch.lean) also handles changing shifts if the earlier boundary comparisons are available as wires and [their cost fits](TlsAuthentication/Foundations/SignStageOffsets.lean).

[The selector](TlsAuthentication/Foundations/SignStageSelect.lean) reads one presence bit and three tag bits. It needs at most one more read per output bit when no server request at this position reads signing randomness. [The service case](TlsAuthentication/Foundations/SignStageService.lean) also fits when the service rows have at most two distinct live wire functions, or a single probe distinguishes the required public request contexts. [The obstruction theorem](TlsAuthentication/Foundations/SignStageResidual.lean) shows why a failed query with a successfully constructed input stage would require at least three different live service inputs.

[The cost proof](TlsAuthentication/Foundations/SignStagePrice.lean) charges four times the individual round size plus a quarter of the endpoint allowance for the shared gates, then pays for all output decisions, addresses and the terminal answer. The sum fits for every adequate deployment. The construction still needs the input and output computations within these allowances. [The calibrated version](TlsAuthentication/Foundations/SignStageHybrid.lean) lets the directly handled rounds and the larger public service schedule coexist in one player. Both `staged_residual` and `mixed_residual` conclude the original signing obligation conditionally. Neither gives the remaining general circuits for arbitrary adaptive histories or terminal answers.

### Replaying signing requests with public service circuits

[Three fixed circuits](TlsAuthentication/Foundations/SignGatesUniform.lean) suffice for the service callbacks on the live signing tape. They compute routing, the exchange and the ServerHello. [The service step](TlsAuthentication/Foundations/SignGatesStep.lean) returns a slot update, a signing question and a function of the future reply. The question is fixed before that reply arrives. Changing the unused signing circuit leaves this entire step unchanged. [The idle case](TlsAuthentication/Foundations/SignGatesIdle.lean) accounts for absent answers.

[Every live prefix](TlsAuthentication/Foundations/SignGatesRun.lean) reaches the correct next question up to directory aliases. The [terminal computation](TlsAuthentication/Foundations/SignGatesOutput.lean) recovers exactly the same answer as the earlier decoder. These proofs use the unchanged reference client.

For the 64-round calibration the accounting has two parts.

* [The schedule](TlsAuthentication/Foundations/SignGatesSchedule.lean) is the same sequence of three circuits repeated up to 64 times. Each execution takes a subsequence. A question at index i can reach at most i + 1 visits, including its own. The two halves of the final instruction can each repeat the whole program. This gives [at most 6,624 calls](TlsAuthentication/Foundations/SignGatesCount.lean) across the player, with at most 192 in one instruction half.
* [The gate price](TlsAuthentication/Foundations/SignGatesPrice.lean) allows 192 component calls per half, each of description size at most 2⁴⁰, with input addresses at most 64 × 2⁴⁰ and extra operand fees up to 100 × 2⁴⁰. The shared gate description then costs at most 677 × 2⁴⁰. [The instruction compiler](TlsAuthentication/Foundations/SignGatesCompile.lean) additionally pays for 29 adaptive reads per required output bit, the signature packet, the fields and the unused halves. The resulting bound is 69,694,037,519,990,425 out of 2⁵⁶ work units. These are units of description size.

[The direct application](TlsAuthentication/Foundations/SignGatesResidual.lean) uses the exact `Residual` predicate required by the shared `signing_work` goal. If that goal fails, one heavy advice cell must defeat every qualifying choice of public circuits at every funded price, as well as the earlier gate-count test.

The missing step is a **single wiring for all samples** in each required family. It must compute the component inputs, simulate the intervening client and record processing and make the required output bits readable within that price. A subsequence for each execution does not supply that wiring. [The reduction](TlsAuthentication/Foundations/SignGatesReduction.lean) identifies one family on which every funded choice would fail if the signing bound failed. [The combined theorem](TlsAuthentication/Foundations/SignGatesAssembly.lean) keeps the constructions for both signing branches, CA, transcript and session explicit.

## What a signing player must compute

[The alternative for the original signature bound](TlsAuthentication/Foundations/SignBitsReduction.lean#L53) uses only the original premises. If the bound fails, fix one attacker and one independent advice value. Lean obtains a shortest list of real executions in the ordinary fresh-message branch whose combined enrollment-seed and signing-tape probability exceeds the primitive allowance. [Distinct list positions have distinct pairs](TlsAuthentication/Foundations/SignBitsFinite.lean#L75-L89). At least one of the following must then hold for the selected list.

* An earlier signing question has a difficult control or message bit. [A question can qualify](TlsAuthentication/Foundations/SignBitsContact.lean#L30-L66) only if some selected execution actually reaches a registered disclosure or a service operation that reads a signing block. This includes a failed signature. The last question is idle.
* The terminal answer has a difficult control or message bit.
* The terminal answer has a difficult signature length or signature bit.

Here “difficult” has a [specific test](TlsAuthentication/Foundations/SignBitsConflict.lean#L18-L29). Fix the round and the half of the instruction. For **every** choice of up to 11,000 initial NAND gates on its live input, there must be **some** output bit that still needs more than four adaptive wire reads. The bit can depend on the initial gates. At each read, whatever position is probed, at least one answer must leave a conflict. After four reads, two actual executions in that branch still require opposite values of this bit. Positions past the end of a packet impose no requirement. This is a necessary condition for failure of the bound. No such conflict has been established.

[The compiler](TlsAuthentication/Foundations/SignBitsProgram.lean) produces both halves of every instruction at a single fixed program size. [The price proof](TlsAuthentication/Foundations/SignBitsShort.lean#L42) covers all admissible deployments. At the numerical calibration it allows 2³⁹ initial gates per half and 29 adaptive reads per bit. The [verifier proof](TlsAuthentication/Foundations/SignHandleLength.lean#L74-L99) shows that a successfully checked signature occupies at most **2,048 bytes** in either verification mode, including randomized verification. That result replaces the 65,535-byte packet allowance when pricing the terminal signature. The [format proof](TlsAuthentication/Foundations/SignBitsControl.lean) removes the common 98-byte prefix and derives the message length from two flags.

The [probability proof](TlsAuthentication/Foundations/SignBitsMass.lean#L61) charges every representative's entire seed-and-tape pair under the original law, even with repeated weighted atoms. The program is chosen before the pair is sampled. For each output bit it suffices to [choose four wires or select wires with at most five observed patterns](TlsAuthentication/Foundations/SignBitsPatterns.lean#L25-L87) that determine its value. Wires may differ between bits. [The two corollaries](TlsAuthentication/Foundations/SignBitsReduction.lean#L95-L110) apply this criterion separately to the ordinary and omitted-ServerHello branches. The criterion remains to be proved for arbitrary network programs. Transcript binding also requires authorization and the earlier signed-message omission estimate.

### Reconstructing the live inputs

* [The passive-prefix compiler](TlsAuthentication/Foundations/SignPassivePaid.lean#L40) recovers the next non-service query from a known public input boundary and the preceding passive client calls. The example charges [33,247,113 bits for four instructions](TlsAuthentication/Foundations/SignPassiveExample.lean#L39). This compiler duplicates continuations. After [17 preceding rounds](TlsAuthentication/Foundations/SignPassiveGrowth.lean#L106) a single instruction already exceeds the calibrated 2⁵⁶-bit budget. This lower bound is specific to the compiler.
* [The service interpreter](TlsAuthentication/Foundations/SignServiceActual.lean#L75) uses the request prefix, public input and the fixed ephemeral tape. It picks the first matching published certificate and preserves the actual oracle response and state across aliases. [The local circuit proof](TlsAuthentication/Foundations/SignServiceCircuits.lean#L72) applies the original routing and exchange cost bounds to reached inputs. It does not price all those computations together or reconstruct the request stream from an arbitrary client conversation.
* [The terminal selector](TlsAuthentication/Foundations/SignHandleTerminal.lean#L80) can use one constant index when all active grants name a single certificate slot. With multiple slots [a charged selector](TlsAuthentication/Foundations/SignHandleKeys.lean#L35) handles up to 128 observable 32-bit labels under its stated layout conditions. A uniform source for the labels, digest and signature is still needed.

## From a captured ClientHello to the exchange game

The [offer comparison](TlsAuthentication/Foundations/OfferTransfer.lean#L68) uses one fixed query sequence for the first public random, the session ID and all the private key shares, including repeated groups. An eligible final instruction can test all those replies and the generator game's auxiliary input.

* [The first connect](TlsAuthentication/Foundations/OfferPart.lean) contains every initial draw. A live suspension needs a new incoming message. No incoming message separates these draws. [Permuting the host rows](TlsAuthentication/Foundations/OfferSwap.lean#L33) therefore moves them together to row one and preserves the initial setup. This costs one generator advantage across all possible positions.
* [The request list](TlsAuthentication/Foundations/OfferPrice.lean#L26) is common to all supported samples. It has at most 429 entries. Its instructions cost at most 494,181 units before the final test. [Failure handling](TlsAuthentication/Foundations/OfferMask.lean#L98) uses the real generator on a blank tape to determine how many requests succeed. The ideal game supplies the corresponding prefix of the replacement tape with the original framing, then a false bit per failed request.
* [Decoding](TlsAuthentication/Foundations/OfferRead.lean#L56) proves that matching a complete real observation on the circuit wires identifies all its draw replies, even with zero-filled reads and variable input lengths. [Negotiation](TlsAuthentication/Foundations/OfferNegotiation.lean#L86) drops later certificate draws. [The selected exchange](TlsAuthentication/Foundations/OfferSelected.lean#L52) now identifies the actual two shares and shared secret in the changed-Finished case outside exchange failure, provided the retry did not generate a new share.

[The session bound](TlsAuthentication/Foundations/OfferSession.lean#L92) constructs a specific recognition circuit. It stores the distinct full observations of the under-budget divergence event. If its [price](TlsAuthentication/Foundations/OfferTable.lean) fits, the bound is

```text
P(under-budget divergence)
    ≤ P(remaining ideal event)
      + 2 × slots × (shares + 1) × exchange advantage
      + generator advantage.
```

[The remaining event](TlsAuthentication/Foundations/OfferSession.lean#L62) retains the original signed flight and requires one of three outcomes. These are a digest discrepancy, fresh retry draws, or a changed Finished with a matching exchange result. The bound leaves open both the size of the recognition circuit for arbitrary programs and the probability of these outcomes. The 494,181 figure pays only for the requests.

## Replaying both ClientHellos

The [input reader](TlsAuthentication/Foundations/GenExecInput.lean) decodes the public input, credentials, service tape and individual draw replies. [The executor](TlsAuthentication/Foundations/GenExecOffer.lean#L45) feeds these replies to the pinned ClientHello builder. For a supported capture it obtains the exact initial bytes and a private state that runs on the recorded draw sequence. A stopped ideal schedule cannot supply a complete set of replies. On a [matching ideal input](TlsAuthentication/Foundations/GenExecSlice.lean#L59), the same bits reconstruct a client-facing service plan with the original branch and the same initial ClientHello. This result concerns the initial offer. It does not assert that a replacement host reproduces the rest of the client execution.

### Choosing the requests

Axiom's [configuration](../../spec/tls/Config.lean) permits two groups and requires at least one initial share. The [decoded extension lists](TlsAuthentication/Foundations/GenExecGroups.lean) contain exactly the configured entries in order. A [valid fresh retry](TlsAuthentication/Foundations/GenExecRetry.lean) must name a group that was advertised without a share. There is at most one such group, even with repeated entries. The generator program can therefore append the only possible fresh-share requests in advance. The [extended schedule](TlsAuthentication/Foundations/GenExecRoute.lean#L37) needs at most 431 requests and 13,824 bytes. Its instructions still cost at most 494,181 work units.

A second request block in the game uses host part two. The real client might receive the retry in another call. [The prefix argument](TlsAuthentication/Foundations/GenExecFront.lean) preserves the initial replies even then. [The local check](TlsAuthentication/Foundations/GenExecQuiet.lean) runs the draws from the post-setup state and checks for zero additional host randomness. [Success suffices](TlsAuthentication/Foundations/GenExecReady.lean) to serve both blocks. No deployment assumption requires this check to pass.

### Charging the comparisons

* [The one-bit compiler](TlsAuthentication/Foundations/GenExecCost.lean) can use 4,900,000 shared gates and a decision tree of depth 15 with the universal resource bounds. At the example calibration it can use 2⁴⁷ shared gates and depth 44. [One explicit construction](TlsAuthentication/Foundations/GenExecPatterns.lean) chooses a set of wire positions for each positive key and shares duplicate clauses. Correct separation and price still need proofs for arbitrary programs.
* [The nonce partition](TlsAuthentication/Foundations/GenExecSlice.lean#L40) fixes the independent deployment sample and the entire ideal suffix. The resulting set of admissible challenge values includes the constraints from the session ID and every initial key share. [Two hash players](TlsAuthentication/Foundations/GenExecDigest.lean) may divide these values, with a separate price check on each nonempty part. A signed omission costs at most the generator advantage plus twice the hash advantage **if** the decision and replays fit.
* [The extended session proof](TlsAuthentication/Foundations/GenExecReduction.lean#L39) pays the failure component of the exchange game and reserves its distinguishing component for the channels. [The residual event](TlsAuthentication/Foundations/GenExecExclude.lean#L38) requires a changed Finished with an identified exchange, or a fresh retry with an actual difference in the extended input and a failed local check. [The remaining channels](TlsAuthentication/Foundations/GenExecChannel.lean#L34) must still handle these outcomes outside the mismatch and digest events.

The [two failure theorems](TlsAuthentication/Foundations/GenExecReduction.lean#L58) give necessary conditions for exceeding the original bounds. They do not establish that every supported deployment admits affordable decision and hash circuits or the required channel simulations. All four general reductions in [Conditional.lean](TlsAuthentication/Conditional.lean) remain open.

### What the draw limit buys

For the 65,536-unit resource vector, Lean now proves that [the local replay check succeeds](TlsAuthentication/Foundations/GenMeterReplay.lean) on every supported capture within the meter. The first four setup draws cost 116. [Decoding the trust anchors](TlsAuthentication/Foundations/GenMeterSetup.lean) can add a variable number of requests. [The counter invariant](TlsAuthentication/Foundations/GenMeterCore.lean) bounds both generator counters by the accumulated fee, charging one unit per call plus the requested bytes. It also handles a zero-byte request. [Each recorded draw](TlsAuthentication/Foundations/GenMeterServed.lean) after setup then returns the same answer with no new host randomness. All of them can be replayed on part one. The general theorem permits a larger limit, where this argument alone gives no such conclusion.

A [remaining accepted execution](TlsAuthentication/Foundations/GenMeterCase.lean) identifies the original service slot, client offset, both negotiated shares, the server's shared secret and a different Finished transcript digest. At calibration there are at most three positions per slot, including the retry position. The [six choices](TlsAuthentication/Foundations/GenMeterUnion.lean) per position are the two groups and three suites. The original multiplier of twelve leaves two allowances per choice.

[One allowance](TlsAuthentication/Foundations/GenMeterSwitch.lean) pays for the successful exchange comparison, expansion and terminal games. The other can absorb two one-sided errors, a missed selection on the real exchange and an ideal selection missed by the real schedule program. [Pointwise simulation](TlsAuthentication/Foundations/GenMeterBridge.lean) makes both errors zero. The terminal games still require eligible programs. [The calibrated alternative](TlsAuthentication/Foundations/GenMeterReduction.lean) proves that a violation requires an unaffordable hash partition, a difficult generator decision or a single supported choice above twice its allowance with no such bridge. It does not construct the required programs for every attacker.

### Retrying after an arbitrarily long setup

[The session reduction](TlsAuthentication/Foundations/GenFullAgreement.lean) now covers every resource vector allowed by the original environment. It removes the separate `Reproducible` condition by changing which observations the generator test must classify. The earlier proof for the 65,536-unit limit remains available.

1. [The encoded ClientHello](TlsAuthentication/Foundations/GenFullSizes.lean) bounds the combined list for the first offer and a possible fresh retry by 1,728 requests and 55,328 requested bytes. Each request fits one generator chunk. This argument uses the length of the extension vector, so it also counts duplicate groups.
2. [A completed setup](TlsAuthentication/Foundations/GenFullInit.lean) has a primary generator and both children. A draw reading host randomness refreshes the primary and one child. [The other child](TlsAuthentication/Foundations/GenFullPost.lean) may then need one internal refresh. [The step proof](TlsAuthentication/Foundations/GenFullStep.lean) shows that the remaining requests in the two offers can run without another draw reading host randomness. A single draw may read many bytes.
3. [The source row](TlsAuthentication/Foundations/GenFullIndex.lean) is found by running the schedule up to its first post-setup random-byte request. [The destination](TlsAuthentication/Foundations/GenFullDestination.lean) is row one if the initial offer needs that input, and row two otherwise. Both indices depend only on enrollment, initial state and the setup row. [Swapping them](TlsAuthentication/Foundations/GenFullGrid.lean) therefore preserves the original distribution. [The prefix proof](TlsAuthentication/Foundations/GenFullPrefix.lean) transfers the actual replies. When the initial offer needs no host input, [the observation equality](TlsAuthentication/Foundations/GenFullCoincide.lean) also covers stopped and failed retry queries.
4. [The probability comparison](TlsAuthentication/Foundations/GenFullMove.lean) now uses positive examples which reproduce the actual retry whenever a fresh share was needed. This avoids demanding identical replies on every independently filled retry row. [The classification proof](TlsAuthentication/Foundations/GenFullClassify.lean) eliminates the earlier missing-retry case and reuses the same exchange and channel selection.

[The outstanding session input](TlsAuthentication/Foundations/GenFullReduction.lean) still asks for a bounded test on the new labeled examples, the last transcript fields and channel simulations for the supported selections. The permutation is a distributional proof. It does not supply an oracle program that can decide membership in the set of positive examples. [The composition](TlsAuthentication/Foundations/GenFullAssembly.lean) shows exactly where these constructions, the CA readers, the signing counts and the omitted-transcript computation enter the original risk and completion statements.

## Circuits for certificate, signing and record inputs

| Reduction | Checked construction | What still needs proof |
| --- | --- | --- |
| Authorization | [A certificate field spanning several rounds](TlsAuthentication/Foundations/CaSourcePackets.lean#L103) can have a split three-byte length header. The original issuance allowance pays for all 16,384 offsets. | The packet slices and wiring must be chosen from independent advice. Arbitrary encrypted certificate bodies still need a source. |
| Signing | [Directory aliases](TlsAuthentication/Foundations/SignSourceAlias.lean#L46) preserve the signing response and state. [A disclosure](TlsAuthentication/Foundations/SignSourceActual.lean#L75) can be selected from a network round and [its payload wired into the next round](TlsAuthentication/Foundations/SignSourceChain.lean#L70). | The general player still needs to compute client and service replies, preserve variable offsets, and supply the terminal answer. |
| Transcript binding | The initial offer comparison above retains the private draws. The [existing hash tests](TlsAuthentication/Foundations/DigestRecognition.lean) give a separate price for recognized digest evidence. | A uniform, affordable test still has to produce the transcript inputs for arbitrary omissions. |
| Session agreement | [The reference preview](TlsAuthentication/Foundations/SessionSourcePreview.lean#L213) stops before the designated issuing reply. [Each ideal server-handshake expansion row](TlsAuthentication/Foundations/SessionSourceChallenge.lean#L48) yields the record requests with the replacement Finished key, independently of the reserved key and IV. | The preview uses the original path. The earlier game substitutions must preserve a suitable path, and an eligible final selector must succeed. |

## What is checked for adaptive executions

The [session inequality](TlsAuthentication/Foundations/SessionSealReduction.lean#L110-L123) connects the new circuit proofs to the original deployment law. Fix a network program and an eligible generator test, two transcript players, and one [exchange and expansion program](TlsAuthentication/Foundations/SessionSealChannel.lean#L23-L35) for each channel guess. The game still supplies the keys. The programs must be selected from the independent parts of the draws.

For each channel the proof charges at most

```text
1520 × record error
+ probability of an ideal expansion hit without a matching record test
+ probability of a successful ideal exchange hit missed by the real expansion test
```

If this sum fits the original two-direction allowance for that channel, Lean proves

```text
P(under-budget divergence)
≤ sessionCost
  + P(ideal generator hit outside exchange failure, with no hash or exchange hit)
  + P(under-budget divergence missed by the real generator test).
```

The first extra probability uses the joint experiment. The second uses the deployment law. The [formal converse for an excessive event](TlsAuthentication/Foundations/SessionSealReduction.lean#L128) says that every choice of programs then exceeds some channel allowance or has positive total missed probability. A proof that suitable programs exist for arbitrary network executions is still needed.

### Why 1520 is sufficient for one channel

* On [an actual divergence](TlsAuthentication/Foundations/SessionAttemptsDecision.lean#L164), outside prefix discrepancies and exchange failure, the record selector commits to a fresh authenticated packet before the successful connect. The decision becomes fixed at a BIO write or a server output. Changing the write result or later history preserves it.
* [The actual-key implication](TlsAuthentication/Foundations/SessionSealActual.lean#L28) connects a matching selector to the original record game's predicate. The traffic secret on this run may be correlated with the flight.
* [The independent-key proof](TlsAuthentication/Foundations/SessionSealTest.lean#L104) constructs and charges up to 16 seal requests. One circuit reads the replies and chooses the sequence number and packet. The request bodies and selector may depend on everything outside the challenge interval, including the independent Finished key.
* [The table proof](TlsAuthentication/Foundations/SessionSealSchedule.lean#L39) bounds the union over all adaptive expansion runs for a **fixed family of selectors**. The largest offered expansion reserve has 1520 bytes. One test per possible start position covers every row, including a cached answer. [The original attempt count](TlsAuthentication/Foundations/SessionSealReserve.lean#L70) already exceeds this charge. The proof does not grant a fresh selector chosen after reading the challenge key.

### What changed for the other three reductions

* **Authorization.** [The projected circuit](TlsAuthentication/Foundations/CaPacketTrial.lean) selects a field at a computed 14-bit offset in a 16 KiB window. [The history proof](TlsAuthentication/Foundations/CaPacketHistory.lean#L119) reads enrollment-dependent disclosure replies under a common wiring layout. [The selection bound](TlsAuthentication/Foundations/CaPacket.lean#L43) charges one CA error per layout and circuit used. Arbitrary server responses and encrypted client inputs still require coverage.
* **Signing.** The [online compiler](TlsAuthentication/Foundations/SignOnline.lean) uses live replies. It charges all projected rounds, checks the exact CertificateVerify prefix and digest widths, and [discharges the last request](TlsAuthentication/Foundations/SignOnlineLast.lean#L61) because it is idle. The earlier digest and control bits and the final answer still need a uniform construction from visible registers.
* **Transcript.** A [zero-byte follow-up](TlsAuthentication/Foundations/DrawSuffixRequest.lean) marks the end of the first reply. A [two-stage circuit](TlsAuthentication/Foundations/DrawSuffixRead.lean) recovers the nonce for arbitrary supported enrollment lengths. [The game proof](TlsAuthentication/Foundations/DrawSuffixGame.lean#L45) transfers any nonce predicate satisfying the gate charge. At calibration, if a signed-omission or divergence event exceeds its allowance, then for **each** 13-byte interval and **any** list of at most 2⁴⁰ candidate values, [more than 2⁻⁶⁴ probability remains outside that list](TlsAuthentication/Foundations/DrawSuffixMass.lean#L38-L78). This is a restriction on a possible excessive event. It leaves open a sufficiently dispersed event.

## What the new proofs remove

[`remaining_of_cuts`](TlsAuthentication/Cuts.lean#L110-L129) constructs all six fields of the original contract from [explicit sufficient conditions](TlsAuthentication/Cuts.lean#L89-L99). It handles any faithful recorder. It uses neither the admitted module nor a replacement security game. The conditions still require proof for arbitrary eligible network programs. [Completion](TlsAuthentication/Cuts.lean#L131-L135) also requires a realizable deployment.

| Reduction | What Lean now proves | What remains |
| --- | --- | --- |
| Authorization | The [selector](TlsAuthentication/Foundations/CaPathSelect.lean#L45) rebuilds the path from the plaintext Certificate body and finds the first child with a registered parent key. On a fresh denied acceptance, [that child's TBS is absent from the entire signing ledger](TlsAuthentication/Foundations/CaPathSelect.lean#L119-L130). The selection [ignores the issuance ledger](TlsAuthentication/Foundations/CaPathInventory.lean). | Recover a candidate from the inputs allowed in the CA experiment at the stated cost. The CA player sees no client plaintext trace. [Rewired rounds and issuer lists](TlsAuthentication/Foundations/CaPathMix.lean) can share the 16,384 charges. |
| Signature | The two [fresh-message events](TlsAuthentication/Foundations/SignBranches.lean) use separate programs. One is for a binding flight and the other is for an omitted ServerHello. [Rewiring two network rounds](TlsAuthentication/Foundations/SignWire.lean) fits the budget. [Wins on other samples](TlsAuthentication/Foundations/SignBranchCellMass.lean) can cover missed mass. | Find suitable outputs for each fixed advice value, or cover the deficit. The online construction now permits variable replies and still needs the wire locations for all relevant inputs. [A failure of either estimate](TlsAuthentication/Foundations/SignBranchCell.lean#L40) isolates one advice value for that same branch. |
| Transcript | [Failed generator replies cancel](TlsAuthentication/Foundations/DrawCancel.lean#L55-L88). [One round reads a decision bit](TlsAuthentication/Foundations/DrawReadout.lean) and [three rewired rounds produce the hash inputs](TlsAuthentication/Foundations/HashWire.lean). [A shared replay proof](TlsAuthentication/Foundations/DigestJoint.lean) handles signed omissions and both session prefix cases. The hash players may depend on all randomness independent of the challenge. | Construct a decision rule that covers enough real events and whose ideal positives have affordable evidence. [The one-player inequality](TlsAuthentication/Foundations/DigestCells.lean) leaves one hash allowance for misses. [Two players](TlsAuthentication/Foundations/DigestRecognition.lean) can divide the required evidence. Neither sees the fresh nonce when its circuit is chosen. |
| Session | [The classification](TlsAuthentication/Foundations/SessionCutFlight.lean#L88) reduces divergence to a prefix digest discrepancy, an exchange failure or a new authenticated record. In the last case, [the first differing packet](TlsAuthentication/Foundations/SessionCutBound.lean#L61) in the accepted ledger has index below 16. This route needs no separate Finished comparison. | Connect the real adaptive execution to the independent exchange, schedule and record games within the work limit. The ledger index gives no count of earlier unsuccessful tests. The [original pricing](TlsAuthentication/Foundations/SessionCutPriceCases.lean) still includes the Finished allowance. |

### Why the full-input lookup cannot close the calibrated case

[The actual circuit bound](TlsAuthentication/Foundations/DigestCapacity.lean#L70-L145) applies even if an arbitrary 32-byte nonce can be supplied separately for each deployment sample. One matching row fixes the service tape and a public input containing a particular service key. Those events are independent. For N service bytes and m rows, the probability of matching **any** row is at most m × 2⁻¹²⁸ / 256ᴺ. The real gate description charges at least one bit per row. At calibration m ≤ 2⁵⁶ and N ≥ 96, giving **at most 2⁻⁸⁴⁰**. Thus the eligible full-input lookup must miss some supported samples of every event above 2⁻⁶⁴. This result only concerns this lookup construction. A circuit that ignores or computes over parts of its input can cover many rows.

[The session split](TlsAuthentication/Foundations/SessionCutPrice.lean#L66) localizes any excess to one component for one attacker. At calibration, for each slot and group, [some fixed value of all other coins](TlsAuthentication/Foundations/SessionCutPriceCalibrated.lean#L50) must leave more than 2¹⁹² possible 32-byte blocks or 2⁴⁴⁸ possible 64-byte blocks on that component. The uniform distribution permits both counts. They alone yield no contradiction.

## What follows from the original hypotheses

[`security_or_exception`](TlsAuthentication/Operational.lean#L100) takes the original environment and primitive games. Either every faithful recorder gives the original security conclusion, or a single eligible network program satisfies at least one of the [four exception predicates](TlsAuthentication/Operational.lean#L24-L36). [The instance theorem](TlsAuthentication/Operational.lean#L110) gives the corresponding alternative for the full assurance, including the relay witness. [The completion theorem](TlsAuthentication/Operational.lean#L120) retains the original realizability requirement.

These are implications in one direction. A failure of the original conclusion would require an exception. An exception can also reflect slack in a reduction, so observing one would not establish a TLS failure. None has been exhibited.

At [the illustrative calibration](TlsAuthentication/Calibration.lean#L16-L20), [`remaining_of_local`](TlsAuthentication/CalibratedCases.lean#L111) proves all six fields of `Remaining` from a [structural condition on every network program](TlsAuthentication/CalibratedCases.lean#L26-L46). Each field retains its own original game hypotheses. [`assurance_of_local`](TlsAuthentication/CalibratedCases.lean#L128) applies this to an instance at those parameters. The structural condition is an extra premise of these two lemmas. Neither the original contract nor the primitive games have acquired that premise.

| Reduction | Cases discharged by the structural condition |
| --- | --- |
| Authorization | For each fixed independent tape and certificate offset, at most 2⁶⁴ public encodings occur, or the individual output bytes have dependencies that fit the work limit. |
| Signature | For each fixed independent tape, at most 2⁶⁴ public encodings occur, or one public bit determines the final action on the relevant inputs. |
| Transcript and session, separately | The supported event uses few enough service tapes or tape and enrollment pairs, or a fixed input width and one 13-byte interval suffice for the nonce test below. |

The last two counts concern only positive-weight samples of the specified event, after excluding overruns. For a service tape of N bytes, [the two general bounds](TlsAuthentication/Foundations/ServiceMassCalibration.lean) charge the number of distinct tapes divided by 256ᴺ or the number of distinct pairs divided by 256ᴺ × 2¹²⁸. They use independent enrollment and service coins. At the calibration, a remaining signed omission or divergence would require **more than 2⁷⁰⁴ distinct service tapes and 2⁸³² tape and enrollment pairs** even for N = 96. Uniform sampling permits that much support. These lower bounds alone cannot exclude an event.

## What a change of recorder can affect

**The set of matching server IDs and the measured risk are invariant.** Fix a deployment satisfying the framing bound and two recorders meeting the original [recording contract](TlsAuthentication/Foundations.lean). For any fixed implementation and eligible network program, [`strong_risk_eq`](TlsAuthentication/Foundations/RecordingIndependent.lean#L82) gives exactly the same risk with either recorder. This equality alone gives no upper bound. It does not need an implementation-equivalence certificate.

1. A successful single-chunk draw advances the child generator counters. [The no-return lemma](TlsAuthentication/Foundations/DrawCounters.lean#L178) counts new generators, reseeds modulo 2³² − 1 and requests between reseeds. A nonempty sequence of fewer than 2³² − 1 such draws cannot return to the same state.
2. [The actual hello builders](TlsAuthentication/Foundations/HelloDemand.lean) fix the request order and bound its length. [Comparing logged prefixes](TlsAuthentication/Foundations/DrawBoundary.lean#L56) now forces the same replies through the relevant server message. Earlier API calls have the same end states. The final call only needs a shared prefix of requests.
3. [The effective ClientHello and handshake secret](TlsAuthentication/Foundations/HelloAgree.lean#L49) therefore agree even on retry. Parsing the same protected records gives [the same input to CertificateVerify](TlsAuthentication/Foundations/SignedAgreementAll.lean#L78), including when the client omitted the final ServerHello from its transcript.
4. [`agree_matches`](TlsAuthentication/Foundations/PeerAgreement.lean#L92) compares one identifier at a time. No existence or uniqueness of a peer is assumed. An agreement witness on an implementation observation supplies a reference path. The observation supplies the adaptive branch. Together these reconstruct the reference execution needed to switch recorders.

[`remaining_of_compilers`](TlsAuthentication/Synthesis.lean#L61) now derives the original [six-field contract](TlsAuthentication/Contract.lean#L83-L124), including its quantifiers over other recorders. [`remaining_of_synthesis`](TlsAuthentication/Synthesis.lean#L69) gives another sufficient route using the byte dependencies and signing cost below. The [input conditions](TlsAuthentication/Synthesis.lean#L27-L39) still have to be proved.

## Authorization

[The executable authority simulator](TlsAuthentication/Foundations/CaExecRun.lean#L46-L103) decodes the CA game's public input and the service credentials that this game supplies. It [replays each service transition](TlsAuthentication/Foundations/CaExecResponse.lean#L89) using the two [independent tape fields](TlsAuthentication/Foundations/CaExecTape.lean#L39) for the chosen slot. [The simulated plan](TlsAuthentication/Foundations/CaExecPlan.lean#L65) follows the network program through arbitrary interleavings, including disclosures, and stops at the original successful connect. The simulated client log and events suffice to recover the Certificate body. No private history, completed network trace or search through the deployment's support is an argument to this function.

[The path selector](TlsAuthentication/Foundations/CaExecSelect.lean) reads only the roots, intermediates and epoch for path building. On a supported, metered acceptance with a denied key, it returns a certificate of at most **16,381 bytes** satisfying the original CA game's forgery predicate. The proof uses the trust policy. The function never checks whether the policy allows the key. [A second implementation](TlsAuthentication/Foundations/CaExecOffset.lean) reproduces the earlier offset answer on all required inputs.

[The authorization alternative](TlsAuthentication/Foundations/CaExecReduction.lean#L96) uses the original game and environment. If authorization fails, there is a fixed program and advice value such that **every** cover of the relevant executions by 16,384 subsets has a hard subset. Each subset may have its own circuit, and subsets may overlap. The union bound charges all players, so the circuits need no membership test. On a hard subset, for every funded choice of shared gates and adaptive reads, some required length or payload bit defeats that choice. [The price proof](TlsAuthentication/Foundations/CaExecBits.lean#L54) guarantees 210,000 shared NAND gates and four adaptive reads per output bit, or 2⁴⁴ shared gates and 29 reads for a 16,384-byte output at calibration. The universal circuit bound remains open.

The earlier semantic approach supplies additional comparisons between runs.

* [`recover_cut`](TlsAuthentication/Foundations/AuthGeneralCut.lean#L153) uses the initial read-key installation and the complete input records through Certificate. This allows fragmented messages and a final record containing bytes after Certificate.
* [`uniform_denied`](TlsAuthentication/Foundations/AuthGeneralUniform.lean#L180) starts from one denied successful capture. For the same program, CA input wires and independent advice, every supported sample gives the same successful run and the same capture. A common offset below 16,384 identifies an output satisfying the CA game's predicate. The proof does not assume a second successful run.
* [`Compiled.covers`](TlsAuthentication/Foundations/CompiledPolicy.lean#L23-L42) converts a zero-query circuit evaluating that answer on the required inputs into the original coverage claim.

[The byte circuit](TlsAuthentication/Foundations/CaSynthesis.lean#L82) permits each output byte to depend on its own subset of input wires. At the illustrative calibration the proved cost covers 16,384 bytes with 27 positions per byte. The same cost estimate exceeds the limit at 28. The proof does not establish the required local dependencies for all attackers.

The earlier schedule selector in `AuthGeneralUniform` uses classical choice. No work bound follows from its existence. For the remaining inputs the [earlier sparse-table and probability tests](TlsAuthentication/Foundations/ReplayResidual.lean#L45-L58) are both insufficient, and the new proof still needs an eligible implementation or a different reduction.

[The exact CA reduction](TlsAuthentication/Foundations/CaExcess.lean) shows that the *same* program must evade every affordable family of candidates and have an offset and independent tape with excessive enrollment mass. Candidates can come from [the CA input](TlsAuthentication/Foundations/CaExactVisible.lean), [a network round with fixed preceding replies](TlsAuthentication/Foundations/CaExactNetwork.lean), or [intermediate registers in such a round](TlsAuthentication/Foundations/CaExactRegisters.lean). The proof still needs coverage or a bound on the fraction those candidates miss when earlier replies vary.

## Signatures

[The adaptive order proof](TlsAuthentication/Foundations/SignGeneralSchedule.lean#L106) treats the slot tape as sampled before the game. The next slot can depend on prior uses. [The dialogue proof](TlsAuthentication/Foundations/SignGeneralDialogue.lean) accounts for failures, disclosure, stopping and padding. [`policy_eq` and `policy_final`](TlsAuthentication/Foundations/SignGeneralPolicy.lean#L58) establish one function of the round and observable wires at fixed independent advice. It produces the required next request and final payload for the actual recorder.

[`program`](TlsAuthentication/Foundations/SignSynthesis.lean#L41) constructs the entire adaptive signing player for an attacker and independent advice. It uses a literal for a constant round and a table on the distinct reachable inputs otherwise. The [work estimate](TlsAuthentication/Foundations/SignSynthesis.lean#L20) sums every instruction, including the final output. [Recorder independence](TlsAuthentication/Foundations/SignedAgreementAll.lean#L113) covers even the nonbinding histories needed for transcript binding. The remaining question is whether the player fits the original work allowance on the hard cases, or whether a cheaper construction suffices.

[A separate zero-query player](TlsAuthentication/Foundations/SignExactSelector.lean) uses one public input bit to choose between valid terminal answers. It permits arbitrarily many enrollment inputs. If the estimate still fails, [one fixed advice value](TlsAuthentication/Foundations/SignExact.lean) must have excess probability over the independently sampled enrollment and signing tapes. At calibration this requires over 2⁶⁴ public inputs. A lookup allocating a row for each distinct observed input cannot fit 2⁵⁶ work in that case. The [size result](TlsAuthentication/Foundations/SignExactCost.lean) only applies to that representation.

## Transcript binding

[Setup erasure](TlsAuthentication/Foundations/SetupErasure.lean#L184) gives the same generator state after completed setup and a minimum charge of 116. [`captured_draws`](TlsAuthentication/Foundations/DrawPath.lean#L93) recovers the legal sequence of real requests and the remaining metered budget. [`Served.test`](TlsAuthentication/Foundations/DrawOracle.lean#L99) justifies the game result along an emitted path. [`real_gap`](TlsAuthentication/Foundations/DrawReal.lean#L67) removes replacement-tape contents from the real side for every adaptive player. [The fixed sequence player](TlsAuthentication/Foundations/DrawScript.lean#L48) charges each instruction. It requires a common sequence of moves.

A stronger result holds for the **first** draw. Fix an eligible network program. The [first connect position](TlsAuthentication/Foundations/DrawPart.lean#L137) follows from the schedule and passive API replies. [Swapping host rows](TlsAuthentication/Foundations/DrawSwap.lean#L64) moves its random bytes to row one, preserving setup and the joint law. The swap depends on enrollment and service state and is its own inverse. It does not condition on acceptance. [All record-faithful captures agree on the first offer](TlsAuthentication/Foundations/DrawFlight.lean#L24).

Consequently, for every such fixed program and a preselected list of 32-byte strings, [`captured_list`](TlsAuthentication/Foundations/DrawBound.lean#L25) bounds the probability of a capture whose first random is listed by

> list length / 2²⁵⁶ + generator advantage.

This requires constant auxiliary input width and a listed comparison circuit within budget. There is no multiplier for the number of possible connect positions. The quantifier over programs is outside the probability. [`captured_detector`](TlsAuthentication/Foundations/DrawBound.lean#L65) also handles a readout depending on the auxiliary input when it rejects failure and the ideal nonce cases are paid for. These results do not show that every signed omission can be detected this way. The remaining [adaptive testers](TlsAuthentication/Foundations/DrawCases.lean#L53-L68) and the signature reduction still need construction.

[A second detector](TlsAuthentication/Foundations/DrawDictionaryFlight.lean#L70) uses the complete auxiliary input and public nonce as its table key. Their lengths can vary between samples. Self-delimitation lets Lean recover the service tape and nonce and excludes failed draws. The [sparse case](TlsAuthentication/Foundations/DrawDictionaryCost.lean#L43) requires the table to fit and its distinct row count to be at most the hash error times 2²⁵⁶. With the full example endpoint width, the estimate fits 11 rows and exceeds the work limit at 12. This is a limit of that estimate. No general bound on the number of relevant rows has been established.

The [constructed pair of programs](TlsAuthentication/Foundations/TranscriptObserved.lean) covers every observed signed omission, including retry. [The two probability comparisons](TlsAuthentication/Foundations/TranscriptTransfer.lean) hold at their calculated sizes. If both sizes fit, one generator charge and one hash charge suffice. [The approximate form](TlsAuthentication/Foundations/TranscriptExcess.lean#L30) permits real hits missed by the tester and ideal positive tests missed by the hash player. Their combined probability can consume the second hash charge. An outstanding case would exceed that allowance for every eligible pair.

[The interval detector](TlsAuthentication/Foundations/DrawWindow.lean) reads the success bit and part of the first nonce. With a fixed auxiliary width at calibration, [any one of the twenty 13-byte intervals](TlsAuthentication/Foundations/DrawWindowCount.lean) with at most 2⁴⁰ distinct observed values suffices. The full set of matching nonces can be much larger. [At the example site](TlsAuthentication/Witness/WindowSecurity.lean), a fixed list of this size has probability at most 2⁻⁶³ of matching a capture by *any* network program and recorder. Those existential quantifiers are inside the probability. This last statement assumes generator security and key separation alone.

## Session agreement

[`session_game_cases`](TlsAuthentication/Foundations/SessionGeneralExchange.lean#L129) classifies every captured divergence using the actual signing slot and the client's checked execution. At least one of the following holds.

1. A pair of distinct transcript inputs has equal challenged digests. The proof includes retry and the cut before Finished.
2. The specified exchange fails for the client's recorded key-share coins and the issuing slot's initial tape.
3. The client verifies Finished for a different digest with the same derived Finished key.

[`session_event_bound`](TlsAuthentication/Foundations/SessionGeneralExchange.lean#L156) bounds the original event by the probability of these cases plus the original slot-collision term. [The session proof](TlsAuthentication/Foundations/CompiledPolicy.lean#L93) also pays for the first-nonce cases above. On the independent replacement tape, [`product_bound`](TlsAuthentication/Foundations/ShareCasesNegotiated.lean#L121) now bounds negotiated exchange mismatches by **2 × slots × (shares + 1) × failure**, where failure is the failure component of the original exchange assumption. Each possible share starts after the two public draws and a prefix of the configured shares. The extra position allows a new share on retry. A union over those positions, two supported groups and all service slots permits adaptive selection.

[`Switch.bound`](TlsAuthentication/Foundations/ShareCasesSwitch.lean#L32) spends that failure term once and retains the distinguishing term for the channel games. It requires a single eligible generator tester that covers real divergence and [simulations for ideal hits outside the mismatch event](TlsAuthentication/Foundations/ShareCasesChannels.lean). The remaining work is to construct this tester and the hash, extraction, schedule, Finished and record transitions within the existing budgets. The ideal-tape estimate by itself says nothing about the probability of a mismatch with the real generator.

[The selected exchange](TlsAuthentication/Foundations/ShareExactSelected.lean) identifies the exact client and server entries and the session secret on non-mismatched negotiations. [The challenge](TlsAuthentication/Foundations/ShareExactChallenge.lean) preserves the complementary observations while resampling the selected bytes. [The successful-case comparison](TlsAuthentication/Foundations/ShareExactSwitch.lean) cancels common failure mass and [the schedule proof](TlsAuthentication/Foundations/ShareExactSchedule.lean) aligns its input key. [The exceptional event](TlsAuthentication/Foundations/ServiceMassSession.lean) must escape both these channel strategies and the direct nonce tests for one fixed attacker.

## A limit of direct replay

[The resource conditions](TlsAuthentication/Foundations/Resources.lean#L176-L186) include `24 * q.draws ≤ q.work`. For any player emitting one instruction per recorded request, [`Emits.necessary`](TlsAuthentication/Foundations/DrawCapacity.lean#L69) proves

> 48 × (number of requests + 1) + 24 × requested bytes ≤ work.

The 48 covers both instruction halves and the final readout is charged once. [`draw_allowance`](TlsAuthentication/Foundations/DrawCapacity.lean#L89) keeps a given environment's deployment and work fixed and sets only the draw limit to `work / 24`. The resulting environment permits an abstract list of one-byte requests under the scalar meter even after charging 116 for setup. No eligible player can emit that whole list.

[The actual trace bounds](TlsAuthentication/Foundations/DrawSourceBudget.lean#L125) exclude those one-byte requests. On a supported capture within the calibrated meter, [the complete route](TlsAuthentication/Foundations/DrawSourceRoute.lean#L26) uses at most 3,845 requests and 3,246,885 work units before readout. The route is chosen separately for each capture. A single program must still choose the later requests adaptively across captures.

## Checking the boundary

Run `lake build` from this package. [The checks](TlsAuthentication/Checks.lean) reject unexpected axioms in the registered deductions. The separate command `lake build +TlsAuthentication.Conditional:olean` builds the open module and reports four admissions. To see the dependency of the headline theorem, check the following in Lean.

```lean
import TlsAuthentication
import TlsAuthentication.Conditional
open TlsAuthentication
#print axioms Foundations.Authority.Machine.components_exist
#print axioms Foundations.Authority.Machine.Uniform.certificate
#print axioms Foundations.Authority.Machine.Uniform.field
#print axioms Foundations.Authority.Machine.stack_eval
#print axioms Foundations.Authority.Machine.calls_price
#print axioms Foundations.Authority.Machine.measured_answer
#print axioms Foundations.Authority.Machine.authorization_from_wiring
#print axioms Foundations.Authority.Machine.first_directive
#print axioms Foundations.Authority.Machine.first_player
#print axioms Foundations.Authority.Machine.first_mass
#print axioms Foundations.Authority.Machine.wire_after_request
#print axioms Foundations.Authority.Cut.decode_minimum
#print axioms Foundations.Authority.Cut.source_count
#print axioms Foundations.Authority.Machine.authorization_or_positions
#print axioms Foundations.Signatures.TapeCount.goal_iff
#print axioms Foundations.Signatures.Order.Observed.executed_components
#print axioms Foundations.Signatures.Order.Observed.resultWith_eq
#print axioms Foundations.Signatures.Order.Observed.scheduled
#print axioms Foundations.Signatures.Order.Observed.price_calibrated
#print axioms Foundations.Signatures.Order.Observed.signature_or_unwired
#print axioms Foundations.Signatures.Order.Observed.residual_or_unwired
#print axioms Conditional.remaining_of_service_wiring
#print axioms Conditional.complete_of_service_wiring
#print axioms Foundations.Generator.Machine.first_query
#print axioms Foundations.Generator.Machine.final_parts
#print axioms Foundations.Generator.Machine.move_full
#print axioms Foundations.Generator.Machine.compare_all_draws
#print axioms Foundations.Generator.Machine.session_all_draws
#print axioms Conditional.remaining_of_full_reads
#print axioms Conditional.risk_of_full_reads
#print axioms Conditional.complete_of_full_reads
#print axioms Foundations.Generator.Machine.session_read
#print axioms Conditional.remaining_of_reads
#print axioms Conditional.risk_of_reads
#print axioms Conditional.complete_of_reads
#print axioms Foundations.Authority.Packet.history_bound
#print axioms Foundations.Signatures.Order.Online.compile_before_last
#print axioms Foundations.Generator.Suffix.tail13
#print axioms Foundations.Origins.SessionCut.Batch.actual
#print axioms Foundations.Origins.SessionCut.Batch.Programs.residual
#print axioms Foundations.Generator.offer_game
#print axioms Foundations.Generator.Offer.session
#print axioms Foundations.Generator.Machine.rebuild_sent
#print axioms Foundations.Generator.Machine.linked_run
#print axioms Foundations.Generator.Machine.retry_schedule
#print axioms Foundations.Generator.Machine.extended_eligible
#print axioms Foundations.Generator.Machine.compare_both
#print axioms Foundations.Generator.Machine.classify_both
#print axioms Foundations.Generator.Machine.session_extended
#print axioms Foundations.Generator.Machine.omission_failure
#print axioms Foundations.Generator.Machine.session_failure
#print axioms Foundations.Generator.Machine.stable_setup
#print axioms Foundations.Generator.Machine.one_part
#print axioms Foundations.Generator.Machine.calibrated_selection
#print axioms Foundations.Generator.Machine.session_windows
#print axioms Foundations.Generator.Machine.calibrated_session_or_heavy
#print axioms Foundations.Authority.Packet.Fragments.packets_bound
#print axioms Foundations.Signatures.Order.Source.chain
#print axioms Foundations.Origins.SessionCut.Batch.adaptive_row
#print axioms Targets.Recorder.DrawSource.calibrated_route
#print axioms Foundations.Generator.transport_bound
#print axioms Foundations.Origins.session_event_bound
#print axioms Foundations.Recording.strong_risk_eq
#print axioms Foundations.Origins.ShareCases.Switch.bound
#print axioms Foundations.Generator.Dictionary.calibrated_capacity
#print axioms Foundations.Origins.SessionCut.session_or_excess
#print axioms Conditional.remaining_of_cuts
#print axioms Conditional.complete_of_cuts
#print axioms Conditional.remaining_of_synthesis
#print axioms Conditional.complete_of_compilers
#print axioms Conditional.assurance_or_exception
#print axioms Calibration.remaining_of_local
#print axioms Witness.Site.Example.seen_thirteen
#print axioms Conditional.axiom_tls_server_authentication
```

The private implementation-equivalence proof is assumed in this project. These checks concern the reference client and the stated transfer interface.
