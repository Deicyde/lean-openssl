module

public import TlsAuthentication.Foundations.SessionGeneralService
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.ClientComp
import all tls.KeySchedule
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Agreement on the effective offer and selected cipher suite

Relate the client's field-by-field parsing to the actual service's
encoded ServerHello. Equal digest algorithms alone do not identify a
suite. The result uses the cipher code on the common wire.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t u : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing} {cfg : Config}
  {hello : Hello} {s : Session} {sh : ServerHello}

private theorem field {α : Type} [Codec α] [LawfulCodec α] (x : α) (bs : Bytes) :
    decodeField α (Codec.encode x ++ bs) = .ok (x,bs) := by
  rw [decodeField,(LawfulCodec.decode_eq_some_iff _ x bs).mpr rfl]
  rfl

private theorem cipher_read {fields : HelloFields}
    (ok : readHello hello (Codec.encode sh) = .ok fields) :
    fields.suite = sh.cipher_suite := by
  change readHello hello (Codec.encode sh.legacy_version ++
    (Codec.encode sh.random ++ (Codec.encode sh.legacy_session_id_echo ++
    (Codec.encode sh.cipher_suite ++ (Codec.encode sh.legacy_compression_method ++
       Codec.encode sh.extensions))))) = .ok fields at ok
  unfold readHello at ok
  obtain ⟨_,v,ok⟩ := bind_ok ok
  rw [field] at v
  cases v
  obtain ⟨_,p,ok⟩ := bind_ok ok
  rw [field] at p
  cases p
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,sid,ok⟩ := bind_ok ok
  let wide : Vec UInt8 0 (2^8-1) := ⟨sh.legacy_session_id_echo.items,
    sh.legacy_session_id_echo.floor_le,
    Nat.le_trans sh.legacy_session_id_echo.le_ceiling (by decide)⟩
  have enc : Codec.encode sh.legacy_session_id_echo = Codec.encode wide := by
    let bs := sh.legacy_session_id_echo.contents
    let out (n : Nat) := Spec.Endian.beFixedBytes n
      ⟨bs.length % UInt8.size ^ n,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ++ bs
    exact congrArg out (show lengthFieldWidth 32 = lengthFieldWidth (2^8-1) by decide +kernel)
  rw [enc,field wide] at sid
  cases sid
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,code,ok⟩ := bind_ok ok
  erw [field sh.cipher_suite] at code
  cases code
  repeat' first | obtain ⟨_,_,ok⟩ := bind_ok ok | split at ok
  all_goals cases ok; rfl

private theorem read_suite {m : Incoming}
    (ok : Runs (readServerHello hello m) t s u) (encoded : m.body.items = Codec.encode sh) :
    Spec.Tls13.cipherSuiteOf? sh.cipher_suite = some s.suite := by
  unfold readServerHello at ok
  obtain ⟨fields, _, hf, ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨read, rfl⟩ := Runs.lift_iff.mp hf
  rw [encoded] at read
  rw [← cipher_read read]
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, _, ok⟩ := Runs.bind_iff.mp ok
    cases ok
  split at ok
  case' h_2 =>
    obtain ⟨_, _, hshare, _⟩ := Runs.bind_iff.mp ok
    cases hshare
  obtain ⟨_, _, hshare, ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨_, rfl⟩ := Runs.pure_iff.mp hshare
  obtain ⟨⟨suite, _⟩, _, hneg, ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨neg, rfl⟩ := Runs.lift_iff.mp hneg
  split at ok
  case' h_2 => cases ok
  obtain ⟨rfl, _⟩ := Runs.pure_iff.mp ok
  unfold negotiateShare at neg
  split at neg
  case' h_2 => cases neg
  rename_i selected
  split at neg
  case' h_2 => cases neg
  split at neg <;> cases neg
  exact selected

private theorem read_offer (h : b.Hellos cfg t hello u) :
    clientHelloMessage (Wire.bytes (lastOffer b)) = some hello.offer := by
  obtain ⟨first,_,built,more⟩ := h
  cases hr : b.retry with
  | none =>
    rw [hr] at more
    obtain ⟨_,_,rfl⟩ := more
    have got := readFirst_eq built
    unfold readFirst at got
    obtain ⟨ch,read,tail⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [lastOffer,hr]
    exact read
  | some pair =>
    rw [hr] at more
    obtain ⟨_,_,_,_,again⟩ := more
    have got := readSecond_eq again
    unfold readSecond at got
    obtain ⟨ch,read,tail⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [lastOffer,hr]
    exact read

public theorem negotiated_offer_suite (h : b.Negotiated cfg t s u)
    (encoded : b.serverHello.body.items = Codec.encode sh) :
    clientHelloMessage (Wire.bytes (lastOffer b)) = some s.offer ∧
      Spec.Tls13.cipherSuiteOf? sh.cipher_suite = some s.suite := by
  obtain ⟨client,initial,hellos,accepted,_,req⟩ := h
  have offer := read_offer hellos
  rw [← Signatures.initial_offer accepted] at offer
  have suite := read_suite accepted encoded
  split at req
  · subst s; exact ⟨offer,suite⟩
  · obtain ⟨_,rfl⟩ := request_recorded req
    exact ⟨offer,suite⟩

public theorem CommonMessages.negotiation (same : CommonMessages b c)
    (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (signed : Signed (g.log a ω v) op peer c) :
    peer.beforeFinished.offer = w.signedSession.offer ∧
      peer.beforeFinished.suite = w.before.suite := by
  obtain ⟨co,sh,enc,cs⟩ := issued_offer_suite honest a ω v signed.issued
  have bodies := congrArg (fun m : Handshake => m.body.items) same.server
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
  obtain ⟨bo,bs⟩ := negotiated_offer_suite neg (bodies.trans enc)
  rw [same.last] at bo
  exact ⟨Option.some.inj (co.symm.trans bo), Option.some.inj (cs.symm.trans bs)⟩

end TlsAuthentication.Foundations.Origins
