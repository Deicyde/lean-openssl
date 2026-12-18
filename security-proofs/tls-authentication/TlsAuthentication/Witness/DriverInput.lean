module

public import TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Foundations.Framing
import all tls.Records.ProtectionTheorems
import all tls.Records.Input
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Connection.State
import all tls.Wire.PresentationTheorems
import all tls.Wire.Presentation
import all tls.Wire
import all Partial
import all HostComp

/-! # Reading one complete handshake record from a longer BIO input

The result is an equation in the original partial host computation.
The driver consumes exactly one record, without any host interaction.
-/

namespace TlsAuthentication.Witness.Site.Driver
open Targets Foundations Spec.TlsConn Spec.Tlsext Spec.Tlsrecord

@[expose] public def consume (s : Spec.TlsConn.State) (rest : Bytes) (keys : Option TrafficKeys) :
    Spec.TlsConn.State :=
  {s with transport.input := rest, records.receivedRecord := true, records.readKeys := keys, records.emptyRecords := 0}

private theorem runGet {α : Type} (env : Env) (s : Spec.TlsConn.State)
    (f : Spec.TlsConn.State → AlertOp α) :
    ((get >>= f : AlertOp α).run env).run s = ((f s).run env).run s := by rfl

private theorem runLift {α β : Type} (env : Env) (s : Spec.TlsConn.State)
    (x : α) (f : α → AlertOp β) :
    ((liftM (Except.ok x : Except Failure α) >>= f : AlertOp β).run env).run s =
      ((f x).run env).run s := by rfl

private theorem runModify {α : Type} (env : Env) (s : Spec.TlsConn.State)
    (g : Spec.TlsConn.State → Spec.TlsConn.State) (f : Unit → AlertOp α) :
    ((modify g >>= f : AlertOp α).run env).run s = ((f ()).run env).run (g s) := by rfl

private theorem take_record (env : Env) (s : Spec.TlsConn.State)
    {α : Type} {accept : Spec.TlsConn.State → Fragment → Except Failure α}
    {h : Header} {body rest msg : Bytes} {keys : Option TrafficKeys} {x : α}
    (input : s.transport.input = Codec.encode h ++ body ++ rest)
    (len : h.length.toNat = body.length)
    (header : checkHeader s.records h = .ok ())
    (fragment : openFragment s.records h body = .ok (.content ContentType.handshake msg,keys))
    (ok : accept s (.content ContentType.handshake msg) = .ok x)
    (nonempty : msg ≠ []) :
    ((readWith accept).run env).run s =
      pure (.ok (some x),consume s rest keys) := by
  have decodeInput : decode (α := Header) s.transport.input = some (h,body ++ rest) := by
    apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
    rw [input,List.append_assoc]
  have enough : ¬ (body ++ rest).length < body.length := by
    rw [List.length_append]; omega
  have present : msg.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
  unfold readWith
  rw [runGet]
  simp only [decodeInput, header, runLift, enough, ↓reduceIte, runModify, len,
    List.drop_left, List.take_left, fragment, ok, present, Bool.false_and, Bool.false_eq_true]
  rfl

private theorem read_complete (env : Env) (s : Spec.TlsConn.State)
    {h : Header} {body rest msg : Bytes} {keys : Option TrafficKeys}
    (input : s.transport.input = Codec.encode h ++ body ++ rest)
    (len : h.length.toNat = body.length)
    (header : checkHeader s.records h = .ok ())
    (fragment : openFragment s.records h body = .ok (.content ContentType.handshake msg,keys))
    (nonempty : msg ≠ []) :
    (readRecord.run env).run s = pure (.ok (some (.handshake msg)),consume s rest keys) := by
  unfold readRecord
  exact take_record env s input len header fragment rfl nonempty

/-- The initial record is plaintext and the complete message is delivered
before the reader installs any keys. -/
public theorem read_clear (env : Env) (s : Spec.TlsConn.State) {msg rest : Bytes}
    (keys : s.records.readKeys = none)
    (input : s.transport.input = Targets.plain ContentType.handshake ProtocolVersion.tls1_2 msg ++ rest)
    (nonempty : msg ≠ []) (size : msg.length ≤ maxPlaintextLength) :
    (readRecord.run env).run s =
      pure (.ok (some (.handshake msg)),consume s rest none) := by
  let h : Header := ⟨ContentType.handshake, ProtocolVersion.tls1_2, UInt16.ofNat msg.length⟩
  have short : msg.length < 65536 := Nat.lt_of_le_of_lt size (by decide)
  have len : h.length.toNat = msg.length := by
    change (UInt16.ofNat msg.length).toNat = _
    rw [UInt16.toNat_ofNat',Nat.mod_eq_of_lt short]
  rw [← Framing.handshakeRecord_eq _ _ short] at input
  refine read_complete env s (body := msg) (h := h) input len ?_ ?_ nonempty
  · have ver : (h.legacy_record_version / 256 != 3) = false := by
      change (ProtocolVersion.tls1_2 / 256 != 3) = false
      decide +kernel
    simp only [checkHeader,keys,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
      ver,Bool.and_false,len,Nat.not_lt.mpr size]
    rfl
  · have tag : (h.type == ContentType.change_cipher_spec) = false := by rfl
    simp only [openFragment,tag,Bool.false_and,Bool.false_eq_true,↓reduceIte,keys]
    rfl

private theorem decode_encrypted (k : TrafficKeys) {raw : Bytes}
    (iv : 8 ≤ k.iv.length) {p : TLSInnerPlaintext}
    (ok : unprotect k.secret.suite k.key k.iv iv k.seq raw = .ok p) :
    ∃ h : Header, ∃ body : Bytes, Codec.encode h ++ body = raw ∧
      h.length.toNat = body.length ∧ h.type = ContentType.application_data ∧
      h.legacy_record_version = ProtocolVersion.tls1_2 ∧ h.length.toNat ≤ maxCiphertextLength := by
  unfold unprotect at ok
  split at ok
  · cases ok
  rename_i header enc decoded
  split at ok
  · cases ok
  rename_i len
  split at ok
  · cases ok
  rename_i allowed
  refine ⟨header,enc,(LawfulCodec.decode_eq_some_iff _ _ _).mp decoded,by omega,?_⟩
  unfold headerAlert at allowed
  split at allowed
  · cases allowed
  rename_i ty
  split at allowed
  · cases allowed
  rename_i ver
  split at allowed
  · cases allowed
  simp only [List.mem_singleton] at ty
  exact ⟨Classical.not_not.mp ty, Classical.not_not.mp ver, by omega⟩

/-- Reading a service ciphertext consumes its entire record and increments
the actual client sequence number. Extra BIO bytes are left untouched. -/
public theorem read_cipher (env : Env) (s : Spec.TlsConn.State) {k : TrafficKeys}
    {raw msg rest : Bytes} (keys : s.records.readKeys = some k)
    (input : s.transport.input = raw ++ rest) (iv : 8 ≤ k.iv.length)
    (sealed : protect k.secret.suite k.key k.iv iv k.seq ContentType.handshake msg 0 = some raw) :
    (readRecord.run env).run s =
      pure (.ok (some (.handshake msg)),consume s rest (some {k with seq := k.seq + 1})) := by
  let p : TLSInnerPlaintext := ⟨msg,ContentType.handshake,0⟩
  have opened := ((protect_eq_some_iff k.secret.suite _ _ iv k.seq raw p).mp sealed).1
  obtain ⟨h,body,frame,len,ty,ver,bound⟩ := decode_encrypted k iv opened
  have nonempty : msg ≠ [] := by
    intro eq
    simp only [protect,eq] at sealed
    contradiction
  rw [← frame] at input
  refine read_complete env s input len ?_ ?_ nonempty
  · simp only [checkHeader,keys,Option.isSome_some,↓reduceIte,headerAlert,ty,ver,
      List.singleton_append, List.mem_cons, true_or, not_true_eq_false, ne_eq,
      Nat.not_lt.mpr bound]
    rfl
  · have tag : (h.type == ContentType.change_cipher_spec) = false := by rw [ty]; rfl
    simp only [openFragment,tag,Bool.false_and,Bool.false_eq_true,↓reduceIte,keys,iv,
      frame,opened]
    rfl

end TlsAuthentication.Witness.Site.Driver
