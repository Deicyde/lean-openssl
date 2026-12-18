module

public import TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Witness.Flight
import all tls.Records.Protection
import all tls.Records.Output
import all tls.Messages.Session
import all tls.Wire
import all tls.KeySchedule

/-!
# Recovering the individual input records of the direct TLS flight

The server emits precisely one plaintext and four protected records. We
retain the actual signing and session history and the sequence number used
to seal each encrypted message.
-/

namespace TlsAuthentication.Witness.Site.Driver
open Targets Foundations Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext
attribute [local irreducible] Service.sealRecords Spec.Tlsrecord.protect
  Direct.session Direct.initialSession Session.serverHandshakeSecret Service.messages

/-- A record produced by the pinned TLS protection function. -/
@[expose] public def Packet (k : Secret) (i : UInt64) (raw : Bytes) (m : Incoming) : Prop :=
  let keys := TrafficKeys.mk k i
  ∃ iv : 8 ≤ keys.iv.length, Spec.Tlsrecord.protect k.suite keys.key keys.iv iv i
    ContentType.handshake (Wire.bytes m.toHandshake) 0 = some raw

public theorem cv_length {cv : CertificateVerify} (len : cv.signature.items.length = 64) :
    (Direct.cvMessage cv).body.items.length = 68 := by
  change (Codec.encode cv).length = 68
  rw [Direct.cvsize,len]

public theorem finish_length {before : Session} (alg : before.suite = Direct.suite) :
    (Direct.finishMessage before).body.items.length = 32 := by
  change (expectedFinished before).length = 32
  rw [Direct.finished_length, alg]

private theorem next_packet {k : Secret} {n : Nat} {msg : Incoming} {rest : List Bytes}
    {ciphertext : Bytes}
    (h : Service.sealRecords k n (Wire.bytes msg.toHandshake :: rest) = some ciphertext) :
    ∃ raw tail, ciphertext = raw ++ tail ∧ Packet k (UInt64.ofNat n) raw msg ∧
      Service.sealRecords k (n+1) rest = some tail := by
  rw [Service.sealRecords] at h
  split at h
  · rename_i iv
    split at h
    · contradiction
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨raw,hp,tail,ht,eq⟩ := h
      cases eq
      exact ⟨raw,tail,rfl,⟨iv,hp⟩,ht⟩
  · contradiction

private theorem packets_four {k : Secret} {a b c d : Incoming} {ciphertext : Bytes}
    (h : Service.sealRecords k 0 [Wire.bytes a.toHandshake,Wire.bytes b.toHandshake,
      Wire.bytes c.toHandshake,Wire.bytes d.toHandshake] = some ciphertext) :
    ∃ w x y z, ciphertext = w ++ (x ++ (y ++ (z ++ []))) ∧
      Packet k 0 w a ∧ Packet k 1 x b ∧ Packet k 2 y c ∧ Packet k 3 z d := by
  obtain ⟨w,_,rfl,pw,h⟩ := next_packet h
  obtain ⟨x,_,rfl,px,h⟩ := next_packet h
  obtain ⟨y,_,rfl,py,h⟩ := next_packet h
  obtain ⟨z,_,rfl,pz,h⟩ := next_packet h
  rw [Service.sealRecords] at h
  cases h
  exact ⟨w,x,y,z,rfl,pw,px,py,pz⟩

private theorem parts {slot : Service.Slot} {d : Service.Draft} {cv : CertificateVerify}
    {hello : Incoming} {s : Session} (shape : Direct.Shape slot d)
    (len : cv.signature.items.length = 64) (alg : s.suite = Direct.suite) :
    let msg := Direct.cvMessage cv
    let fin := Direct.finishMessage s
    let b := Service.flight slot d hello msg fin
    (Service.messages b).flatMap fragments =
      [Wire.bytes d.extensions.toHandshake,Wire.bytes d.certificate.toHandshake,
        Wire.bytes msg.toHandshake,Wire.bytes fin.toHandshake] := by
  have sigSmall : (Wire.bytes (Direct.cvMessage cv).toHandshake).length ≤
      Spec.Tlsrecord.maxPlaintextLength := by
    rw [Direct.bytes_length,cv_length len]; decide
  have finSmall : (Wire.bytes (Direct.finishMessage s).toHandshake).length ≤
      Spec.Tlsrecord.maxPlaintextLength := by
    rw [Direct.bytes_length,finish_length alg]; decide
  simp only [Service.messages, Service.flight, shape.noRequest, Option.toList_none, List.map_nil,
    List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil,
    Direct.one_fragment _ shape.sizeExt, Direct.one_fragment _ shape.sizeCert,
    Direct.one_fragment _ sigSmall, Direct.one_fragment _ finSmall]

set_option maxRecDepth 8192 in
private theorem unwrap_sent {slot : Service.Slot} {d : Service.Draft}
    {offer : ClientHello} {hello : Incoming} {shared : Bytes} {cv : CertificateVerify}
    (sent : (Direct.protectedReply slot d offer hello shared cv).1 ≠ []) :
    let msg := Direct.cvMessage cv
    let before := Direct.session offer shared (Service.flight slot d hello msg msg)
    let fin := Direct.finishMessage before
    let wire := Service.flight slot d hello msg fin
    ∃ ct op, Service.sealRecords before.serverHandshakeSecret 0
        ((Service.messages wire).flatMap fragments) = some ct ∧
      Direct.protectedReply slot d offer hello shared cv =
        (Service.clear hello.toHandshake ++ ct,
          [.sign op,.finish 0 ⟨d.name,d.key,before,fin.toHandshake⟩]) ∧
      op.sid = 0 := by
  unfold Direct.protectedReply at sent ⊢
  dsimp only at sent ⊢
  generalize Service.sealRecords _ _ _ = result at sent ⊢
  cases result with
  | none => contradiction
  | some ct => exact ⟨ct,_,rfl,rfl,rfl⟩

/-- Every nonempty direct reply consists of the exact five successive
input records with the client's initial read key and the server's history. -/
public theorem packets {slot : Service.Slot} {d : Service.Draft}
    {offer : ClientHello} {hello : Incoming} {shared : Bytes} {cv : CertificateVerify}
    (shape : Direct.Shape slot d) (len : cv.signature.items.length = 64)
    (sent : (Direct.protectedReply slot d offer hello shared cv).1 ≠ []) :
    let msg := Direct.cvMessage cv
    let before := Direct.session offer shared (Service.flight slot d hello msg msg)
    let fin := Direct.finishMessage before
    let read := (Direct.initialSession d offer hello shared).serverHandshakeSecret
    ∃ a b c d' op, Direct.protectedReply slot d offer hello shared cv =
      (Service.clear hello.toHandshake ++ (a ++ (b ++ (c ++ (d' ++ [])))),
        [.sign op,.finish 0 ⟨d.name,d.key,before,fin.toHandshake⟩]) ∧
      op.sid = 0 ∧ Packet read 0 a d.extensions ∧ Packet read 1 b d.certificate ∧
      Packet read 2 c msg ∧ Packet read 3 d' fin := by
  obtain ⟨ct,op,sealed,eq,sid⟩ := unwrap_sent sent
  let msg := Direct.cvMessage cv
  let before := Direct.session offer shared (Service.flight slot d hello msg msg)
  have alg : before.suite = Direct.suite := by unfold before Direct.session; rfl
  rw [parts shape len alg, ← Direct.same_key slot d offer hello shared cv
    shape.direct shape.noRequest] at sealed
  obtain ⟨a,b,c,d',rfl,r⟩ := packets_four sealed
  exact ⟨a,b,c,d',op,eq,sid,r⟩

end TlsAuthentication.Witness.Site.Driver
