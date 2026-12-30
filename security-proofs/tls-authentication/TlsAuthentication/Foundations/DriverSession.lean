module

public import TlsAuthentication.Foundations.DriverProtected
public import TlsAuthentication.Foundations.HelloSecret
import all TlsAuthentication.Foundations.HelloSecret
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Handshake
import all TlsAuthentication.Targets.Client
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.Authentication
import all tls.Wire

/-!
# From the effective offer and final ServerHello to CertificateVerify

A successful ServerHello ends a record. The pinned reader then returns
its session without any further action or message. Both the transcript
and the traffic secret used by the BIO scanner come from that result.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext

@[expose] public def acceptedMessage (v : Observation) (offer : Hello) (msg : Handshake) :
    Option (Bytes × Handshake) :=
  match readServerHello offer ⟨msg,true⟩ with
  | .pure initial => messageBody v initial.serverHandshakeSecret initial.helloTranscript
  | _ => none

variable {addr : Vector UInt8 4} {r : Recorder} {x : Sample} {v : Observation}
  {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

private theorem read_session (v : Observation) {offer : Hello} {msg : Incoming}
    {initial : Session} (read : Runs (readServerHello offer msg) t initial t) :
    acceptedMessage v offer msg.toHandshake =
      messageBody v initial.serverHandshakeSecret initial.helloTranscript := by
  have full : (⟨msg.toHandshake,true⟩ : Incoming) = msg := by
    rw [← Recorder.hello_boundary read]
  rw [acceptedMessage,full,silent_value read rfl]

private theorem unchanged {initial before : Session}
    (next : match b.request with
      | none => before = initial.record b.extensions
      | some req => readCertificateRequest (initial.record b.extensions) req = .ok before) :
    initial.serverHandshakeSecret = before.serverHandshakeSecret ∧
      initial.helloTranscript = before.helloTranscript := by
  split at next
  · rw [next]
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,rfl⟩ := request_recorded next
    exact ⟨rfl,rfl⟩

public theorem accepted_message (cap : Captured r addr x v last t b w)
    (bio : b.FromBIO v last w) :
    ∃ (offer : Hello) (tail : Trace), b.Hellos x.config t offer tail ∧
      acceptedMessage v offer b.serverHello.toHandshake =
        some (Experiment.signedBytes w,w.signature.toHandshake) := by
  have valid := Recorder.valid_wire cap.2.2.2.2.1 cap.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
  have transcript := (Recorder.negotiated_bytes valid neg).1
  obtain ⟨offer,initial,offered,read,_,next⟩ := neg
  obtain ⟨key,hello⟩ := unchanged (b := b) (initial := initial) (before := w.before) next
  refine ⟨offer,_,offered,?_⟩
  rw [read_session v read,key,hello]
  exact message_body cap bio _ transcript

end TlsAuthentication.Foundations.Signatures.Order.Observed
