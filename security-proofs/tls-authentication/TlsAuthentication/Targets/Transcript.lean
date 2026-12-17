module

public import TlsAuthentication.MissingFlight

/-!
# Transcript obligations for the first authenticated server flight

The order and encoding below are independent of the session update code. Inputs
are framed handshake messages, with record boundaries retained for checks only.
See [RFC 9846 §4.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.1) and
[§4.5.2](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.2).
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext

/-- Chronological inputs through server Finished. A retry includes the actual
HelloRetryRequest and the second ClientHello that answers it. -/
public structure Wire where
  clientHello : Handshake
  retry : Option (Incoming × Handshake)
  serverHello : Incoming
  extensions : Incoming
  request : Option Incoming
  certificate : Incoming
  signature : Incoming
  finished : Incoming

namespace Wire

/-- Message tags and the Finished record boundary. The accepting execution
separately supplies the parsing and negotiation checks on the bodies. -/
@[expose] public def Valid (b : Wire) : Prop :=
  b.clientHello.msg_type = HandshakeType.client_hello ∧
  (∀ hrr second, b.retry = some (hrr, second) →
    hrr.msg_type = HandshakeType.server_hello ∧ second.msg_type = HandshakeType.client_hello) ∧
  b.serverHello.msg_type = HandshakeType.server_hello ∧
  b.extensions.msg_type = HandshakeType.encrypted_extensions ∧
  (∀ req, b.request = some req → req.msg_type = HandshakeType.certificate_request) ∧
  b.certificate.msg_type = HandshakeType.certificate ∧
  b.signature.msg_type = HandshakeType.certificate_verify ∧
  b.finished.msg_type = HandshakeType.finished ∧ b.finished.endsRecord = true

/-- A one-byte type and a three-byte network-order length, then the body. The
inputs below are a bounded Handshake body or a hash digest. -/
@[expose] public def frame (tag : UInt8) (body : List UInt8) : List UInt8 :=
  [tag, UInt8.ofNat (body.length / 65536), UInt8.ofNat (body.length / 256),
    UInt8.ofNat body.length] ++ body

@[expose] public def bytes (m : Handshake) : List UInt8 :=
  frame m.msg_type m.body.items

/-- In the retry branch only, replace ClientHello1 by a synthetic message_hash
(type 254). The final ServerHello is included unconditionally, even when its random
matches the retry sentinel. Any difference from the client needs explicit accounting. -/
@[expose] public def helloBytes (b : Wire) (suite : Spec.Tls13.Suite) : List UInt8 :=
  let first := bytes b.clientHello
  let prefixBytes := match b.retry with
    | none => first
    | some (retry, second) =>
      frame 254 (Spec.Tls13.transcriptHash suite first) ++ bytes retry.toHandshake ++ bytes second
  prefixBytes ++ bytes b.serverHello.toHandshake

@[expose] public def beforeCertificate (b : Wire) (suite : Spec.Tls13.Suite) : List UInt8 :=
  b.helloBytes suite ++ bytes b.extensions.toHandshake ++
    b.request.toList.flatMap (fun req => bytes req.toHandshake)

@[expose] public def throughCertificate (b : Wire) (suite : Spec.Tls13.Suite) : List UInt8 :=
  b.beforeCertificate suite ++ bytes b.certificate.toHandshake

/-- Server CertificateVerify signs the context and the digest through Certificate. -/
@[expose] public def signedBytes (b : Wire) (suite : Spec.Tls13.Suite) : List UInt8 :=
  List.replicate 64 0x20 ++ "TLS 1.3, server CertificateVerify".toUTF8.toList ++ [0] ++
    Spec.Tls13.transcriptHash suite (b.throughCertificate suite)

@[expose] public def throughSignature (b : Wire) (suite : Spec.Tls13.Suite) : List UInt8 :=
  b.throughCertificate suite ++ bytes b.signature.toHandshake

@[expose] public def throughFinished (b : Wire) (suite : Spec.Tls13.Suite) : List UInt8 :=
  b.throughSignature suite ++ bytes b.finished.toHandshake

/-- Keep every handshake send and receive, including its direction and the exact
message boundaries in each send. Ignore local actions and compatibility CCS. -/
@[expose] public def traffic (t : Trace) : Trace :=
  t.filter fun step => match step with
    | .incoming _ | .action (.send _) _ => true
    | _ => false

/-- Exact sequence of handshake exchanges before the final client flight. -/
@[expose] public def exchanges (b : Wire) : Trace :=
  [.action (.send [bytes b.clientHello]) ()] ++
    b.retry.toList.flatMap (fun pair =>
      [.incoming pair.1, .action (.send [bytes pair.2]) ()]) ++
    [.incoming b.serverHello, .incoming b.extensions] ++
    b.request.toList.map Step.incoming ++
    [.incoming b.certificate, .incoming b.signature, .incoming b.finished]

/-- The remaining handshake send is exactly the final client flight. Its contents
are checked by the handshake proof and do not enter the server transcript. -/
@[expose] public def Records (b : Wire) (t : Trace) : Prop :=
  ∃ finalFlight, traffic t = b.exchanges ++ [.action (.send finalFlight) ()]

/-- Bind each cryptographic cut to the same messages and negotiated hash. Keep
the signature input explicit so a wrong role or domain separator also fails. -/
@[expose] public def Binds (b : Wire) (w : Flight) : Prop :=
  let suite := w.before.suite
  b.Valid ∧ w.certificate = b.certificate ∧ w.signature = b.signature ∧
  w.finished = b.finished ∧ w.before.helloTranscript = b.helloBytes suite ∧
  w.before.transcript = b.beforeCertificate suite ∧
  w.certified.transcript = b.throughCertificate suite ∧
  Experiment.signedBytes w = b.signedBytes suite ∧
  w.signedSession.transcript = b.throughSignature suite ∧
  w.completed.transcript = b.throughFinished suite

end Wire
end TlsAuthentication.Targets
