# Does Axiom’s TLS client accept this server?

**Yes, for two concrete families of inputs through the complete client driver.** The unchanged client returns `1` on the second `connect`, enters `connected`, and installs application traffic secrets whose bytes agree with the server in both directions. The general result covers every nonempty reply to a successfully built first offer at the protocol and record layers. Extending the driver result to all ordinary inputs remains open.

## What Lean proves for arbitrary inputs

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

The protocol relation `Runs` describes the messages and action results consumed by the client program. It allows a build trace to be supplied. The driver additionally has to realize that trace by executing the random generator, reading records, managing the BIO buffers and resuming the program. The next result checks that stronger claim on explicit inputs.

## What the full client actually returns

[`SampleRun.connected`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L33-L48) evaluates the original client and the constructed server. The server receives the exact bytes drained from the client. Its output is the exact input written back. [`client_steps`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L50-L66) also gives the individual step equations for every intermediate state reachable by the first call on these inputs.

| Client call | Result |
| --- | --- |
| `connect` | `-1` with the ClientHello pending |
| `bioRead 65535` | 191 bytes |
| `bioWrite` of the complete server flight | 616 bytes |
| `connect` | `1`, handshake done, no unread input, 64 bytes of client output |

The [final checks](TlsAuthentication/Witness/ClientRun.lean#L32-L74) require exactly ServerHello, EncryptedExtensions, Certificate, CertificateVerify with Ed25519, and Finished in order. They compare the reported DER with the issued leaf and both installed application secret byte strings with the corresponding server computations. [The relay proof](TlsAuthentication/Witness/ClientCalls.lean#L63-L117) reconstructs the original four calls, then runs them through the existing five-round relay.

The [two families](TlsAuthentication/Witness/SampleRun.lean#L22-L61) exercise the ordinary CA and the fallback after the primary CA and service start with identical seed halves. Lean [checks both issuer choices](TlsAuthentication/Witness/SampleRun.lean#L112-L131). Each family fixes 64 enrollment bytes, 64 server bytes, and 48 host bytes. All 32 remaining server bytes and all 16,592 remaining host bytes may vary independently. The [prefix proof](TlsAuthentication/Witness/ClientPrefix.lean#L60-L100) shows why those bytes cannot change the result. The private keys here are public test fixtures and must never be used in production.

[`positive_probability`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L68-L71) proves that the relay’s raw delivery probability is strictly positive under the original unconditioned law. No computational security bound enters this argument. Positive probability alone gives no useful lower bound near 99%.

## Trust and reproduction

The default package includes the general theorem, record proof, [checker soundness](TlsAuthentication/Witness/ClientRun.lean#L105-L145), [replay](TlsAuthentication/Witness/ClientCalls.lean#L28-L86) and [extension to arbitrary unused bytes](TlsAuthentication/Witness/SampleRun.lean#L80-L96). Its [regression checks](TlsAuthentication/Checks.lean) allow only `propext`, `Classical.choice` and `Quot.sound` for these results.

One [closed Boolean calculation](TlsAuthentication/Witness/SampleRun.lean#L96-L110) evaluates the two complete runs and two public-key inequalities. The optional [`computed`](TlsAuthentication/Witness/ConcreteAcceptance.lean#L21-L22) uses `native_decide`. The concrete driver and positive-probability theorems therefore trust Lean’s native evaluation in addition to the kernel. Replaying those theorems alone does not recheck the compiled calculation. The default package keeps that dependency out of the general proofs.

Run from the repository root with the pinned Lean toolchain.

```sh
cd security-proofs/tls-authentication
lake build
lake env leanchecker --verbose TlsAuthentication
lake env leanchecker --fresh --verbose TlsAuthentication
lake build +TlsAuthentication.Witness.ConcreteAcceptance:olean
lake env leanchecker --verbose TlsAuthentication.Witness.ConcreteAcceptance
lake env lean -s 65536 --run CheckAcceptance.lean
```

[The independent executable check](CheckAcceptance.lean) calls the original API operations directly, bypassing the Boolean checker. For each CA branch it repeats the run with the last byte withheld. In both truncated cases the second call returns `-1`, reports events through CertificateVerify, and leaves the handshake incomplete. This is a runtime control.

To inspect the trust boundary, run Lean on the following file in the package environment.

```lean
import TlsAuthentication
import TlsAuthentication.Witness.ConcreteAcceptance
open TlsAuthentication.Witness.Site
#print axioms Example.accepts_wire
#print axioms SampleRun.accepted_family
#print axioms SampleRun.connected
#print axioms SampleRun.positive_probability
```

## What remains open

[`ClientSteps`](TlsAuthentication/Witness/ConditionalSite.lean#L56-L69) quantifies over all supported inputs. It requires a successful first offer on all tapes, selection and a successful exchange on every nonreserved tape, and actual driver completion on the reply. [`steps_of_all`](TlsAuthentication/Witness/ClientSteps.lean#L55-L74) gives one sufficient route to that goal. The example families cover only two choices of the bytes used by the cryptography. The general protocol theorem assumes a successful build and a nonempty reply, and leaves the uniform driver argument open. The [remaining deployment requirements](EIGHT-GAMES.md) also include key counting, costs and implementation coverage. No WASM or deployed OpenSSL execution was checked here.
