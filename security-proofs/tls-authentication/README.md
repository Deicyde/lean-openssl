# TLS 1.3 client authentication checks

This package proves necessary conditions for successful execution of the
[client handshake](../../spec/tls/Client.lean). It imports the existing specification
directly. It makes no changes to the TLS client.

## Reproduce

From the repository root, with the pinned Lean 4.35.0 toolchain available, run

```sh
cd security-proofs/tls-authentication
lake build
lake env leanchecker --verbose TlsAuthentication
```

The build includes [regression checks](TlsAuthentication/Checks.lean). They prove
that every session admits a correctly encoded Finished body, that a wrong body
fails, and that a receive cannot consume a message of the wrong type. The build
also checks the axiom dependencies of the main results against an allowlist of
`propext`, `Classical.choice`, and `Quot.sound`. The second command replays the
package declarations with Lean's kernel.

## What follows from success

[**`authentication_checks_required`**](TlsAuthentication/Handshake.lean) proves

```lean
Runs (handshake cfg) t () [] → ∃ w : Flight, w.Checked cfg t
```

The proof follows both branches of HelloRetryRequest and both paths through the
optional CertificateRequest. It extracts one ordered sequence of checks from the
same execution.

1. [Certificate](TlsAuthentication/Certificate.lean) parses to a nonempty list.
   The client's certificate policy succeeds with the configured DNS name, decoded
   trust anchors and supplied time. The public key comes from the first certificate.
2. [CertificateVerify](TlsAuthentication/Signature.lean) passes the client's checker
   under that same key. The scheme is legal and offered. For an RSA leaf,
   `Flight.Checked.rsa` gives the concrete RSA-PSS verification equation on the
   server signature input, including the digest-length salt parameter.
3. [Finished](TlsAuthentication/Finished.lean) ends its record and contains exactly
   the expected verify data. `Flight.transcripts` shows which encoded handshake
   message, including its header, is appended before each subsequent computation.
4. The client requests its final send and both application key changes.
   [**`handshake_driver_suffix`**](TlsAuthentication/Driver.lean) identifies the
   remaining program just before those two key changes. For any starting state
   and environment, the [specification driver](../../spec/tls/Connection/Driver.lean)
   running that remainder enters the connected stage, installs the server read
   secret and client write secret, and resets both sequence numbers and the
   empty-record count.

## Scope and next step

[`Runs`](TlsAuthentication/Execution.lean) describes finite paths through
`ClientComp`. A receive must match a requested type. Action replies, including
time and randomness, may take any value of the requested type. The trace
contains private proof data and is unsuitable for logging or network output.
The theorem assumes a successful path. The Finished example alone does not
demonstrate reachability of a complete handshake.

The session before Certificate is existential. The statement does not reconstruct
the earlier transcript from wire bytes. The next step is to prove that executions
starting at setup and reaching the first successful connect through the record
driver produce such a path, including across suspensions.

Certificate acceptance is relative to the repository's policy. An argument that
an authorized peer actually participated would additionally need sound identity
and trust assumptions, a model of honest signing and compromise, and a security
argument linking accepted signatures and Finished values to peer sessions.
The results here give no forgery probability, secrecy bound, or implementation
equivalence theorem.
