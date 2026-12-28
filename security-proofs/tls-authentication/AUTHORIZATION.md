# Which certificate replays fit the CA game?

**The CA input and the allowed independent advice determine the certificate body.** Lean proves that a finite circuit can reproduce it. The original [authorization theorem](TlsAuthentication/Conditional.lean#L28-L43) also imposes a work limit. The general case at that limit remains open.

[The uniform extraction proof](REDUCTIONS.md#authorization) gives one common certificate offset for matching game inputs and independent advice. Compiling that function within the original work budget remains open.

[The path selector](TlsAuthentication/Foundations/CaPathSelect.lean#L45) finds one fresh certificate from the plaintext without guessing an offset. The [mixed bound](TlsAuthentication/Foundations/CaPathMix.lean) can spend part of the allowance on rewired rounds and the rest on a dictionary of issuer keys. The input to the CA game does not include the received plaintext body.

## What the player can know

Fix a network program and fix the service tape and the bounded grid of client random bytes. Enrollment is still sampled by the game. The [independence proof](TlsAuthentication/Foundations/IndepCoins.lean) permits averaging back over this fixed advice without guessing it.

1. [Decoding the input](TlsAuthentication/Foundations/ReplayInput.lean) proves that two supported runs with the same zero-padded input wires have the same public configuration, credential map and CA book. They can have different enrollment seeds.
2. [Server replay](TlsAuthentication/Foundations/ReplayServer.lean) fixes the adaptive schedule and the history for each log. The proof compares the service operations, including disclosure. It does not assume equality of the private server states.
3. [Client replay](TlsAuthentication/Foundations/ReplayLog.lean) follows the replies along the adaptive branch. The [recorder](TlsAuthentication/Foundations/Causal.lean) makes its choices using only bytes already consumed by that call and the whole-second clock. Answers past the measured budget cannot change those choices.
4. [`replay_flight`](TlsAuthentication/Foundations/ReplayClient.lean#L71) gives equality of the observation, last client state, trace, wire data, certificate flight and service history **between two captured reference runs**. It makes no claim about the private state of a compiled binary.

## What fits the original work limit

A [finite table](TlsAuthentication/Foundations/ReplayTable.lean) chooses one answer for each distinct required input. The choices use classical existence. [The compiler](TlsAuthentication/Foundations/Lookup.lean) constructs a NAND circuit with all wire and operand addresses charged. [The offset decoder](TlsAuthentication/Foundations/Extract.lean) costs at most 54 more bits. [`finite_body`](TlsAuthentication/Foundations/ReplayBody.lean#L83) proves the unrestricted existence result at an explicitly computed price. That price can exceed the original game limit.

The [selective reduction](TlsAuthentication/Foundations/ReplayResidual.lean#L93) considers a separate table for each program, independent advice and byte offset below 16,384. A row is required only for a supported, within-budget success with an unissued, verifying certificate at that offset. The count is the number of distinct authority input encodings among those samples. The player does not have to recognize the event.

| Checked case | Consequence |
| --- | --- |
| [Zero CA error](TlsAuthentication/Foundations/ReplayLiteral.lean) | The original resource floor pays for every fixed body. Finite additivity extends the zero bound to sample-dependent answers. This argument alone would lose a factor for positive error. |
| [Sparse lookup](TlsAuthentication/Foundations/ReplaySparse.lean) | At most *n* − 1 input positions suffice for *n* nonempty rows. The charged estimate covers up to [10,948,699 rows](TlsAuthentication/Foundations/ReplayPrice.lean#L63-L76) at the example resources. This threshold concerns the estimate for this compiler. |
| [Enrollment mass](TlsAuthentication/Foundations/ReplayMass.lean#L24-L85) | The independent selection bound charges at most *n* × 2⁻¹²⁸ per offset. At the [example error](TlsAuthentication/Calibration.lean#L16-L20) of 2⁻⁶⁴, up to 2⁶⁴ rows suffice without a CA circuit. |

The two tests apply separately to each selection of fixed advice. The proof uses the original union over offsets and charges the overrun once. It assumes neither a new security game nor a bigger work limit.

[The byte-by-byte construction](TlsAuthentication/Foundations/CaSynthesis.lean#L82-L108) gives a further sufficient condition. For each output byte, choose up to 27 input wires at the example calibration. Two relevant rows agreeing on those wires must give the same byte whenever both packets contain it. Different bytes may use different wires. Lean checks the combined cost of all 16,384 byte tables, including operand and output addresses. It remains open whether the necessary dependencies hold in general.

## What remains

For positive CA error with a nontrivial union bound, [`Residual`](TlsAuthentication/Foundations/ReplayResidual.lean#L48-L60) requires an eligible CA player for the cases that exceed both tests. On each required input that player must return a candidate satisfying the existing CA predicate. [Reproducing the full certificate body](TlsAuthentication/Foundations/ReplayResidual.lean#L55-L61) is sufficient. The number of rows meeting the edge condition has no established upper bound small enough to discharge this requirement in general.

There is a checked reason to avoid enumerating all successful inputs. Under the environment, nonnegative prices, risk budget and raw delivery requirements, [some fixed advice has more than 2¹²⁷ distinct delivered inputs](TlsAuthentication/Foundations/ReplayMass.lean#L102). This already excludes failures and overruns. Even after projecting the wire positions, [one row per such input exceeds the 2⁵⁶ work limit](TlsAuthentication/Foundations/ReplayPrice.lean#L97) for this compiler. This lower bound concerns the delivery table. It says nothing about how many rows contain an unissued edge or how small a direct computation can be.

[`security_of_residual`](TlsAuthentication/ReplayBounds.lean#L32-L51) composes this narrower obligation with the signature, transcript and session simulations. The original [four open statements](TlsAuthentication/Conditional.lean#L28-L133) retain their hypotheses and still depend on `sorryAx`. The checked package and the concrete relay example are built separately from that file.

## Grouping samples by the certificate that works

The [pooled construction](TlsAuthentication/Foundations/AuthoritySubset.lean#L64)
lets one charged player cover unissued edges at different offsets. Each
successful sample must have at least one candidate on its assigned list.
The list and the positions used to select it are fixed for each network
program and independent advice before the enrollment is drawn.

At the example's work limit, [29 public input bits](TlsAuthentication/Foundations/AuthoritySubsetLists.lean#L133-L150)
can select a list of up to 16,384 candidate certificates. A second sufficient condition lets
[43 selected bits choose a single candidate](TlsAuthentication/Foundations/AuthoritySubsetWires.lean#L49)
by enumerating the final 14 bits. There is no limit on the number of
enrollment inputs in a class. A shared candidate must actually witness
an edge for each sample it covers.

[The mixed bound](TlsAuthentication/Foundations/AuthoritySubsetLists.lean#L155)
also permits a list of exceptional full input encodings. If the largest
candidate list has length n and there are m exceptions, it suffices that
n · 2⁶⁴ + m ≤ 2⁷⁸ at the example's numerical advantages. This follows by
charging a CA player per candidate position and using the enrollment mass
bound on exceptions. The construction leaves open the existence of a
suitable grouping for every network program.
