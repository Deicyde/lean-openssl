module

public import TlsAuthentication.Foundations.CaptureTrace
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.CertificateEvent
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# The two ClientHellos and HelloRetryRequest in the transcript

All reconstructed encodings agree with the bytes in the original trace,
including the synthetic message_hash header. This result deliberately stops
before the final ServerHello, whose inclusion is a separate check.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.TlsClient Spec.Tlsext.Presentation
open Witness.Site.Direct

variable {cfg : Config} {b : Wire} {t u : Trace} {offer : Hello}

private theorem frame_eq (m : Handshake) :
    handshake? m.msg_type m.body.items = some (Codec.encode m) := by
  have h : vectorOf? m.body.items = some m.body := by
    unfold vectorOf?
    split
    · rfl
    · exact False.elim (by rename_i ne; exact ne ⟨m.body.floor_le, m.body.le_ceiling⟩)
  rw [handshake?, h]
  rfl

private theorem client_bytes {ch : ClientHello} {bs : Bytes}
    (read : clientHelloMessage bs = some ch) :
    handshake? HandshakeType.client_hello ch.encode = some bs := by
  obtain ⟨m,tag,body,eq⟩ := (clientHelloMessage_eq_some_iff _ _).mp read
  rw [← tag, ← body, ← eq]
  exact frame_eq m

private theorem server_codec : LawfulCodec ServerHello :=
  LawfulCodec.ofFields (β := ServerHello)
    (fun s => (s.legacy_version, s.random, s.legacy_session_id_echo, s.cipher_suite,
      s.legacy_compression_method, s.extensions))
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

private theorem retry_bytes {m : Incoming} {sh : ServerHello}
    (tag : m.msg_type = HandshakeType.server_hello)
    (h : readHelloRetryRequest offer m = .ok (some sh)) :
    handshake? HandshakeType.server_hello (Codec.encode sh) = some (Wire.bytes m.toHandshake) := by
  have dec : Codec.decodeExact m.body.items = some sh := by
    unfold readHelloRetryRequest at h
    dsimp only at h
    split at h
    case' h_2 => cases h
    split at h
    case' isFalse => cases h
    split at h
    case' h_2 => cases h
    split at h
    · obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      cases h
    cases h
    assumption
  letI := server_codec
  rw [(LawfulCodec.decodeExact_eq_some_iff _ _).mp dec, ← tag, ← encoded]
  exact frame_eq _

private theorem first_bytes {bs : Bytes} (built : Runs (buildClientHello cfg) t (offer,bs) u) :
    handshake? HandshakeType.client_hello offer.first.encode = some bs ∧ offer.retry = none := by
  have parsed := readFirst_eq built
  unfold readFirst at parsed
  obtain ⟨ch,read,tail⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨client_bytes read,rfl⟩

private theorem second_bytes {bs : Bytes} {h : Hello} {retry : ServerHello}
    (built : Runs (buildClientHello2 cfg h retry) t (offer,bs) u) :
    offer.first = h.first ∧ ∃ ch, offer.retry = some (retry,ch) ∧
      handshake? HandshakeType.client_hello ch.encode = some bs := by
  have parsed := readSecond_eq built
  unfold readSecond at parsed
  obtain ⟨ch,read,tail⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨rfl,ch,rfl,client_bytes read⟩

/-- The exact transcript bytes up through the effective ClientHello. -/
@[expose] public def offeredBytes (b : Wire) (suite : Spec.Tls13.Suite) : Bytes :=
  let first := Wire.bytes b.clientHello
  match b.retry with
  | none => first
  | some (retry, second) =>
    Wire.frame 254 (Spec.Tls13.transcriptHash suite first) ++
      Wire.bytes retry.toHandshake ++ Wire.bytes second

private theorem synthetic (suite : Spec.Tls13.Suite) (bs : Bytes) :
    Spec.Tls13.messageHash suite bs = Wire.frame 254 (Spec.Tls13.transcriptHash suite bs) := by
  unfold Spec.Tls13.messageHash
  rw [encoded]
  rfl

public theorem offered_bytes (h : b.Hellos cfg t offer u) (valid : b.Valid)
    (suite : Spec.Tls13.Suite) :
    ∃ hellos, offer.encodings = some hellos ∧
      Spec.Tls13.transcriptPrefix suite hellos = offeredBytes b suite := by
  obtain ⟨first,_,started,again⟩ := h
  obtain ⟨bytes,noneYet⟩ := first_bytes started
  unfold offeredBytes
  cases e : b.retry with
  | none =>
    rw [e] at again
    obtain ⟨_,_,rfl⟩ := again
    refine ⟨[Wire.bytes b.clientHello],?_,rfl⟩
    simp only [Hello.encodings,bytes,noneYet,Option.bind_eq_bind,Option.bind_some]
    rfl
  | some p =>
    obtain ⟨r,m⟩ := p
    rw [e] at again
    obtain ⟨retry,_,_,recognized,built⟩ := again
    obtain ⟨same,ch,reused,second⟩ := second_bytes built
    have hrr := retry_bytes (valid.2.1 _ _ e).1 recognized
    refine ⟨[Wire.bytes b.clientHello,Wire.bytes r.toHandshake,Wire.bytes m],?_,?_⟩
    · simp only [Hello.encodings,same,bytes,reused,hrr,second,Option.bind_eq_bind,Option.bind_some]
      rfl
    · simp only [Spec.Tls13.transcriptPrefix, synthetic,List.flatten_cons,List.flatten_nil,
        List.append_nil,List.append_assoc]

end TlsAuthentication.Targets.Recorder
