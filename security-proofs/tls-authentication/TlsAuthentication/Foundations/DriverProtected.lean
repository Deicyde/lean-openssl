module

public import TlsAuthentication.Foundations.AuthGeneralBody
public import TlsAuthentication.Foundations.SignedAgreementAll
import all TlsAuthentication.Foundations.AuthGeneralBody
import all TlsAuthentication.Foundations.SignedAgreementAll
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Handshake
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Transcript
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.Connection.State
import all tls.Wire
import all tls.Wire.Presentation
import all Spec

/-!
# Recovering the exact CertificateVerify input and handshake

Read the input BIO using the negotiated server handshake traffic secret.
Decode the messages through CertificateVerify, preserving the optional
CertificateRequest. The caller supplies the hello transcript actually
recorded by the client, including its sentinel convention.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

/-- Return the protected transcript through Certificate and the following
CertificateVerify message. The remainder of the BIO is immaterial. -/
@[expose] public def protectedPart (frames : Bytes) : Option (Bytes × Handshake) := do
  let (ext,rest) ← decode (α := Handshake) frames
  let (first,rest) ← decode (α := Handshake) rest
  let (cert,rest) ← if first.msg_type = HandshakeType.certificate_request then
    decode (α := Handshake) rest else some (first,rest)
  let (signature,_) ← decode (α := Handshake) rest
  let req := if first.msg_type = HandshakeType.certificate_request then Wire.bytes first else []
  return (Wire.bytes ext ++ req ++ Wire.bytes cert,signature)

public theorem protected_part {b : Wire} {frames : Bytes}
    (valid : b.Valid) (head : b.encryptedFlight <+: frames) :
    protectedPart frames =
      some (Wire.bytes b.extensions.toHandshake ++
        (b.request.toList.flatMap fun m => Wire.bytes m.toHandshake) ++
        Wire.bytes b.certificate.toHandshake,b.signature.toHandshake) := by
  obtain ⟨more,rfl⟩ := head
  have no : b.certificate.toHandshake.msg_type ≠ HandshakeType.certificate_request := by
    change b.certificate.msg_type ≠ _
    rw [valid.2.2.2.2.2.1]
    decide
  cases req : b.request with
  | none =>
    simp only [Wire.encryptedFlight,req,Option.toList_none,List.flatMap_nil,
      List.append_nil,List.append_assoc,protectedPart,Authority.Stream.parse,
      Option.bind_eq_bind,Option.bind_some,no,↓reduceIte]
    rfl
  | some m =>
    have tag : m.toHandshake.msg_type = HandshakeType.certificate_request :=
      valid.2.2.2.2.1 m req
    simp only [Wire.encryptedFlight,req,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,protectedPart,Authority.Stream.parse,
      Option.bind_eq_bind,Option.bind_some,tag,↓reduceIte]
    rfl

/-- The scanner uses only the observed input size for fuel. -/
@[expose] public def messageBody (v : Observation) (s : Secret) (hello : Bytes) :
    Option (Bytes × Handshake) :=
  let input := Authority.Stream.input v
  let frames := Authority.Stream.read s input.length 0 input
  (protectedPart frames).map fun pair =>
    (Spec.TlsClient.signedContent (Spec.Tls13.transcriptHash s.suite (hello ++ pair.1)),pair.2)

variable {addr : Vector UInt8 4} {r : Recorder} {x : Sample} {v : Observation}
  {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

public theorem protected_input (bio : b.FromBIO v last w) :
    b.encryptedFlight <+: Authority.Stream.read w.before.serverHandshakeSecret
      (Authority.Stream.input v).length 0 (Authority.Stream.input v) := by
  obtain ⟨clear,encrypted,_,_,fed,plain,opened,_⟩ := bio
  change Authority.Stream.input v = clear ++ encrypted ++ last.transport.input at fed
  rw [fed]
  exact Authority.Stream.messages plain opened _ (Nat.div_le_self _ _)

public theorem message_body (cap : Captured r addr x v last t b w)
    (bio : b.FromBIO v last w) (hello : Bytes)
    (eq : hello = Recorder.offeredBytes b w.before.suite ++
      (if b.sentinel then [] else Wire.bytes b.serverHello.toHandshake)) :
    messageBody v w.before.serverHandshakeSecret hello =
      some (Experiment.signedBytes w,w.signature.toHandshake) := by
  have wire := cap.2.2.2.2.1
  have valid := Recorder.valid_wire wire cap.2.2.2.2.2.1
  have sig := (Recorder.same_messages wire cap.2.2.2.2.2.2.1).2.1
  have suite : w.certified.suite = w.before.serverHandshakeSecret.suite := rfl
  rw [Experiment.signedBytes,cap.through]
  simp only [messageBody,protected_part valid (protected_input bio),Option.map_some,
    actualThrough,suite,sig,eq,List.append_assoc]

end TlsAuthentication.Foundations.Signatures.Order.Observed
