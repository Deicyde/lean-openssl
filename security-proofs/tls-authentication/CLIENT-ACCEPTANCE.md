# Does Axiom’s TLS client accept this server?

**Yes, for every supported tape outside the reserved server random.** Lean proves that the original client connects to the constructed server, reports the issued certificate and installs the same application traffic secrets as the server in both directions. The [exact raw delivery probability](TlsAuthentication/Witness/AllInputs.lean#L30-L33) is **1 − 2⁻²⁵⁶** under the original law. This settles the honest delivery threshold. [Adversarial authentication](FIRST-CONNECT.md) remains conditional.

[Uniform setup and draws](TlsAuthentication/Witness/UniformRng.lean) and [nonzero honest X25519 exchange](TlsAuthentication/Witness/HonestExchange.lean) discharge the driver premises for all supported ordinary tapes. [The same five-round relay](TlsAuthentication/Witness/ExactDelivery.lean) receives no server flight on the reserved random. [Relay termination and observable transfer](TlsAuthentication/Witness/RelayTransfer.lean) cover both cases when the implementation certificate applies.

## How the driver follows the protocol trace

[`Driver.executes`](TlsAuthentication/Witness/DriverExecution.lean#L71-L136) applies to any supported joint tape where the server random differs from the reserved HelloRetryRequest value. For the example front end and any backup derivation, it needs three facts about the input.

1. The actual setup returns the configured client with an initial generator state and consumes 48 host random bytes.
2. From that state the two public draws and one private draw yield 32 bytes each, with the specified successor states and no further host calls.
3. The server scalar comes from bytes 32 through 63 of the server tape, counting from zero. Its X25519 exchange with the generated client share is nonzero.

The conclusion is the existing [`Handshake.Accepted`](TlsAuthentication/Witness/ClientRun.lean#L105-L113) predicate. Both client calls, the bytes exchanged and the server’s private log are consequences. The theorem takes no successful ClientHello, server response, trace, client acceptance or security game as a premise.

| What Lean derives | How it connects the proof to the original client |
| --- | --- |
| First `connect` | [Construct the offer](TlsAuthentication/Witness/DriverOffer.lean#L266-L340) from the three draws. [Execute the send and suspend](TlsAuthentication/Witness/DriverFirst.lean#L83) on an empty input BIO with `WANT_READ`. |
| Server reply | [Recover the exact handshake actions](TlsAuthentication/Witness/DriverTrace.lean#L97-L121) and [split the emitted bytes](TlsAuthentication/Witness/DriverPackets.lean) into ServerHello and four protected records with sequence numbers 0 through 3. |
| Receiving and resuming | Prove the original [record reads](TlsAuthentication/Witness/DriverInput.lean), [message splitting](TlsAuthentication/Witness/DriverMessage.lean), [loop bounds and stopping conditions](TlsAuthentication/Witness/DriverLoop.lean) and [continuations](TlsAuthentication/Witness/DriverActions.lean#L79-L132) for the [five records](TlsAuthentication/Witness/DriverSecond.lean#L81-L104). |
| Second `connect` | [Emit the client flight and install keys](TlsAuthentication/Witness/DriverOutput.lean#L101), [recover the exact events](TlsAuthentication/Witness/DriverEvents.lean#L99) and [derive the actual API result](TlsAuthentication/Witness/DriverCall.lean#L98). |

## The underlying protocol proof

[`Example.accepts_wire`](TlsAuthentication/Witness/ClientAcceptance.lean#L15-L47) quantifies over the backup derivation and every supported joint tape in the one-slot model. It takes two execution premises.

1. Axiom’s `buildClientHello` has a successful trace returning the client state and bytes.
2. The constructed service returns nonempty bytes when given the original serializer’s initial record containing those bytes.

The theorem produces a 616-byte reply with a nonempty server history and a successful execution of Axiom’s [handshake program](../../spec/tls/Client.lean#L25). The clear record contains ServerHello. The remaining ciphertext opens under the client’s handshake read secret to the exact encrypted flight used by that execution. The proof derives the server selection and the shared key. It takes no certificate acceptance, signature verification, Finished verification, security game or client success premise.

| Proof step | Evidence |
| --- | --- |
| Tie the actual input record to the server’s selected offer | [Server entry point](TlsAuthentication/Witness/ClientReply.lean#L45-L100) and [public parsing](TlsAuthentication/Witness/PublicFrontProof.lean#L122-L150) |
| Recover the client’s private share and prove agreement on the X25519 exchange | [Client builder](TlsAuthentication/Witness/ClientOffer.lean#L111-L169) and [ServerHello validation](TlsAuthentication/Witness/ClientHelloRead.lean#L152-L265) |
| Check the signed DER leaf for `example.com` under the configured root at the modeled time | [Certificate path for every 64-byte enrollment seed](TlsAuthentication/Witness/ClientPath.lean#L354-L376) |
| Verify Ed25519 CertificateVerify and Finished, then send the client Finished and install application keys | [Transcript and client actions](TlsAuthentication/Witness/ClientFinish.lean#L111-L213) and [complete handshake](TlsAuthentication/Witness/ClientFinish.lean#L233-L292) |
| Open the actual ciphertext at successive sequence numbers and reassemble the same message bytes | [Record proof](TlsAuthentication/Witness/ClientRecords.lean#L23-L140) using [Axiom’s protection theorem](../../spec/tls/Records/ProtectionTheorems.lean#L55-L60) |

## What the full client actually returns

[`SampleRun.connected`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L47-L62) proves the following four calls for both issuer choices. The server receives the bytes drained from the client, and its entire output is written back. [`client_steps`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L64-L80) proves the step equations for every intermediate state reachable by the first call on these inputs.

| Client call | Result |
| --- | --- |
| `connect` | `-1` with the ClientHello pending |
| `bioRead 65535` | 191 bytes |
| `bioWrite` of the complete server flight | 616 bytes |
| `connect` | `1`, handshake done, no unread input, 64 bytes of client output |

The [final checks](TlsAuthentication/Witness/ClientRun.lean#L32-L74) require exactly ServerHello, EncryptedExtensions, Certificate, CertificateVerify with Ed25519, and Finished in order. They compare the reported DER with the issued leaf and both installed application secret byte strings with the corresponding server computations. [The relay proof](TlsAuthentication/Witness/ClientCalls.lean#L63-L117) reconstructs the original four calls, then runs them through the existing five-round relay.

The [two families](TlsAuthentication/Witness/SampleRun.lean#L22-L61) exercise the ordinary CA and the fallback after the primary CA and service start with identical seed halves. Lean [checks both issuer choices](TlsAuthentication/Witness/SampleRun.lean#L112-L131). Each family fixes 64 enrollment bytes, 64 server bytes, and 48 host bytes. All 32 remaining server bytes and all 16,592 remaining host bytes may vary independently. The [prefix proof](TlsAuthentication/Witness/ClientPrefix.lean#L60-L100) shows why those bytes cannot change the result. The private keys here are public test fixtures and must never be used in production.

The two families remain useful checks of the concrete CA branches. [The uniform proof](TlsAuthentication/Witness/UniformDelivery.lean) varies every source of randomness and discharges all three original `ClientSteps` obligations. It uses no computational security premise.

## Trust and reproduction

[`SampleRun.executed`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L22-L30) discharges the driver premises separately for the two fixed inputs. The kernel checks [both Ed25519 inequalities](TlsAuthentication/Witness/DriverKeys.lean#L21-L28), [setup](TlsAuthentication/Witness/DriverRng.lean#L27), the [three handshake draws](TlsAuthentication/Witness/DriverRngDraws.lean) and [both X25519 results](TlsAuthentication/Witness/DriverExchange.lean#L20-L33). The [generator checkpoints](TlsAuthentication/Witness/DriverRngData.lean) are candidate values. Lean checks the [ticket](TlsAuthentication/Witness/DriverRngTicket.lean), [cookies](TlsAuthentication/Witness/DriverRngCookies.lean) and subsequent transitions from the original generator definitions.

The [original Boolean certificate](TlsAuthentication/Witness/SampleRun.lean#L96-L102) is unchanged. [`computed`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L32-L36) uses the two inequalities and [converts the proved executions back to successful checks](TlsAuthentication/Witness/DriverCheck.lean#L23-L29). The concrete runs require no trusted compiler evaluation. [Default regressions](TlsAuthentication/Checks.lean) and [concrete regressions](CheckDriver.lean) reject any dependency outside the three standard axioms listed above.

From the repository root with the pinned Lean toolchain, run the general proof first.

```sh
cd security-proofs/tls-authentication
lake build
lake env leanchecker --fresh --verbose TlsAuthentication
```

The optional concrete target uses kernel reduction for the cryptographic inputs. Allow several minutes and tens of GiB of memory. Limit concurrent build jobs on smaller systems.

```sh
lake build +TlsAuthentication.Witness.AllInputs:olean +TlsAuthentication.Witness.ConcreteAcceptance:olean
lake env lean CheckDriver.lean
lake env leanchecker --fresh --verbose TlsAuthentication.Witness.AllInputs
lake env lean -s 65536 --run CheckAcceptance.lean
```

[The independent executable check](CheckAcceptance.lean) calls the original API operations directly, bypassing the Boolean checker. For each CA branch it repeats the run with the last byte withheld. In both truncated cases the second call returns `-1`, reports events through CertificateVerify, and leaves the handshake incomplete. This is a runtime control.

## What remains open

The [remaining deployment requirements](EIGHT-GAMES.md) include key counting, adversarial resource use and implementation coverage. [The authentication proof](FIRST-CONNECT.md) additionally needs an invariant for arbitrary connect calls and reductions to the computational games. No deployed OpenSSL or WASM binary is certified here.
