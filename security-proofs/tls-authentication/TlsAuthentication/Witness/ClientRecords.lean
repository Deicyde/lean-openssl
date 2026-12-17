module

public import TlsAuthentication.Witness.ClientReply
public import tls.Records.ProtectionTheorems
import all TlsAuthentication.Witness.Flight
import all tls.Records.Protection
import all tls.Records.Output
import all tls.Messages.Session
import all tls.Wire

/-!
# Opening the constructed flight with the client's handshake key

The actual bytes have to open to the same messages used by the protocol
proof. This uses correctness of record protection, with no security game.
-/

namespace TlsAuthentication.Witness.Site.Direct
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsrecord
attribute [local irreducible] Service.sealRecords protect unprotect session initialSession
  Session.serverHandshakeSecret Service.messages

/-- Every ciphertext produced by the service is accepted by the original
unprotect operation with its actual sequence number. -/
public theorem opens_sealed (k : Secret) (seq : Nat) (parts : List Bytes) (out : Bytes)
    (ok : Service.sealRecords k seq parts = some out) :
    ProtectedRecords k seq out parts.flatten := by
  induction parts generalizing seq out with
  | nil => rw [Service.sealRecords] at ok; cases ok; exact .nil
  | cons x xs ih =>
    rw [Service.sealRecords] at ok
    split at ok
    · rename_i iv
      split at ok
      · contradiction
      · rename_i small
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
        obtain ⟨raw,h,more,rest,eq⟩ := ok
        cases eq
        let p : TLSInnerPlaintext := ⟨x,ContentType.handshake,0⟩
        have opened := ((protect_eq_some_iff k.suite _ _ iv (UInt64.ofNat seq) raw p).mp h).1
        have record := ProtectedRecords.record (secret := k) (seq := seq) (inner := p)
          (Nat.lt_of_not_ge small) iv opened (.inl rfl) (ih _ _ rest)
        simpa only [p, ↓reduceIte, List.flatten_cons] using record
    · contradiction

private theorem chunks (xs : Bytes) (n i : Nat) :
    ((List.range i).map fun j => (xs.drop (j*n)).take n).flatten = xs.take (i*n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.take_add]
    simp

private theorem rejoin (xs : List Bytes) : (xs.flatMap fragments).flatten = xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatten_append,ih,List.flatten_cons]
    have join : (fragments x).flatten = x := by
      unfold fragments
      dsimp only
      rw [chunks, List.take_of_length_le]
      unfold maxPlaintextLength
      omega
    rw [join]

private theorem messages_join (b : Wire) :
    ((Service.messages b).flatMap fragments).flatten = b.encryptedFlight := by
  rw [rejoin]
  unfold Service.messages Wire.encryptedFlight
  cases b.request <;> simp [List.append_assoc]

private theorem same_key (slot : Service.Slot) (d : Service.Draft) (offer : ClientHello)
    (hello : Incoming) (shared : Bytes) (cv : CertificateVerify)
    (direct : slot.retry = none) (noreq : d.request = none) :
    (initialSession d offer hello shared).serverHandshakeSecret =
      (session offer shared (Service.flight slot d hello (cvMessage cv) (cvMessage cv))).serverHandshakeSecret := by
  have eq := transcript_before_finished slot d offer hello shared cv direct noreq
  have keep (s : Session) (m : Handshake) :
      (s.record m).serverHandshakeSecret = s.serverHandshakeSecret := by
    unfold Session.serverHandshakeSecret Session.record
    rfl
  rw [← eq,keep,afterCertificate,keep,keep]
  unfold initialSession
  rfl

private theorem opens_clear (m : Handshake) (ct : Bytes)
    (len : (Service.clear m ++ ct).length = 616) :
    ClearRecords (Service.clear m) (Wire.bytes m) := by
  rw [Service.clear,Targets.plain,List.length_append,List.length_append] at len
  have h : (Wire.bytes m).length < 65536 := by omega
  have clear := ClearRecords.handshake (version := ProtocolVersion.tls1_2) h .nil
  simpa only [List.append_nil,Service.clear] using clear

set_option maxRecDepth 8192 in
private theorem unwrap {slot : Service.Slot} {d : Service.Draft}
    {offer : ClientHello} {hello : Incoming} {shared : Bytes} {cv : CertificateVerify}
    (size : (protectedReply slot d offer hello shared cv).1.length = 616) :
    let msg := cvMessage cv
    let before := session offer shared (Service.flight slot d hello msg msg)
    let wire := Service.flight slot d hello msg (finishMessage before)
    ∃ ct, Service.sealRecords before.serverHandshakeSecret 0
        ((Service.messages wire).flatMap fragments) = some ct ∧
      (protectedReply slot d offer hello shared cv).1 = Service.clear hello.toHandshake ++ ct := by
  unfold protectedReply at size ⊢
  dsimp only at size ⊢
  generalize Service.sealRecords _ _ _ = result at size ⊢
  cases result with
  | none => contradiction
  | some ct => exact ⟨ct,rfl,rfl⟩

/-- The clear record carries ServerHello. The remaining ciphertext opens
to the protocol's encrypted flight, using the client's first read secret. -/
public theorem opens_reply {slot : Service.Slot} {d : Service.Draft}
    {offer : ClientHello} {hello : Incoming} {shared : Bytes} {cv : CertificateVerify}
    (direct : slot.retry = none) (noreq : d.request = none)
    (size : (protectedReply slot d offer hello shared cv).1.length = 616) :
    let msg := cvMessage cv
    let before := session offer shared (Service.flight slot d hello msg msg)
    let wire := Service.flight slot d hello msg (finishMessage before)
    let read := (initialSession d offer hello shared).serverHandshakeSecret
    ∃ ciphertext, (protectedReply slot d offer hello shared cv).1 =
        Service.clear hello.toHandshake ++ ciphertext ∧
      ClearRecords (Service.clear hello.toHandshake) wire.inboundClear ∧
      ProtectedRecords read 0 ciphertext wire.encryptedFlight := by
  let msg := cvMessage cv
  let before := session offer shared (Service.flight slot d hello msg msg)
  let wire := Service.flight slot d hello msg (finishMessage before)
  let read := (initialSession d offer hello shared).serverHandshakeSecret
  have same : read = before.serverHandshakeSecret := same_key slot d offer hello shared cv direct noreq
  obtain ⟨ct,sealedOk,reply⟩ := unwrap size
  refine ⟨ct,reply,?_,?_⟩
  · rw [reply] at size
    simpa only [Wire.inboundClear,Service.flight,direct,Option.map_none,Option.toList_none,
      List.flatMap_nil,List.nil_append] using opens_clear _ ct size
  · have ok := opens_sealed _ _ _ _ sealedOk
    rw [messages_join,← same] at ok
    exact ok

end TlsAuthentication.Witness.Site.Direct
