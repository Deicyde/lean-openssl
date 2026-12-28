module

public import TlsAuthentication.Foundations.Population
public import TlsAuthentication.Foundations.CaptureBinding
public import TlsAuthentication.Foundations.RecordOpening
import all TlsAuthentication.Foundations.ReadOpen
import all TlsAuthentication.Foundations.CaptureBinding
import all tls.Records.Protection
import all tls.Records.Keys
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all Endian
import all EndianTheorems

/-!
# Recovering the protected messages from the input BIO

The scanner sees the input byte stream, the server handshake secret and
a public iteration limit. It does not use client events, message offsets,
the path verdict, a peer identity or the consumed-record boundary.
-/

namespace TlsAuthentication.Foundations.Authority.Stream
open Targets Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsrecord

@[expose] public def openPacket (secret : Secret) (seq : Nat) (raw : Bytes) :
    Option TLSInnerPlaintext :=
  let keys := TrafficKeys.mk secret 0
  if iv : 8 ≤ keys.iv.length then
    (unprotect secret.suite keys.key keys.iv iv (UInt64.ofNat seq) raw).toOption
  else none

/-- Before the protected epoch, skip all plaintext records. A compatibility
CCS also consumes no sequence number inside the protected epoch. -/
@[expose] public def read (secret : Secret) : Nat → Nat → Bytes → Bytes
  | 0, _, _ => []
  | n+1, seq, kind :: a :: b :: hi :: lo :: rest =>
    let len := hi.toNat * 256 + lo.toNat
    let more := rest.drop len
    if rest.length < len then []
    else if kind = ContentType.application_data then
      match openPacket secret seq ([kind,a,b,hi,lo] ++ rest.take len) with
      | none => []
      | some inner =>
        (if inner.type = ContentType.handshake then inner.content else []) ++
          read secret n (seq+1) more
    else read secret n seq more
  | _+1, _, _ => []

variable {sec : Secret} {seq n : Nat} {body raw frames : Bytes}

private theorem read_step (kind : ContentType) (version : UInt16) (more : Bytes)
    (size : body.length < 65536) :
    read sec (n+1) seq (plain kind version body ++ more) =
      if kind = ContentType.application_data then
        match openPacket sec seq (plain kind version body) with
        | none => []
        | some inner =>
          (if inner.type = ContentType.handshake then inner.content else []) ++
            read sec n (seq+1) more
      else read sec n seq more := by
  have length : (UInt8.ofNat (body.length / 256)).toNat * 256 +
      (UInt8.ofNat body.length).toNat = body.length := by
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    omega
  have enough : ¬ body.length + more.length < body.length := by omega
  simp only [plain,List.cons_append,List.nil_append,read,length,List.take_left,List.drop_left,
    List.length_append, enough, ↓reduceIte]

/-- The original opening check establishes both the packet framing and
the next step of the scanner, including the actual inner content. -/
private theorem packet {inner : TLSInnerPlaintext} {iv : 8 ≤ (TrafficKeys.mk sec 0).iv.length}
    (opened : unprotect sec.suite (TrafficKeys.mk sec 0).key (TrafficKeys.mk sec 0).iv
      iv (UInt64.ofNat seq) raw = .ok inner) :
    (∃ ver payload, raw = plain ContentType.application_data ver payload ∧
      payload.length < 65536) ∧ openPacket sec seq raw = some inner := by
  refine ⟨?_,by simp only [openPacket,dite_eq_left iv,opened,Except.toOption]⟩
  letI : LawfulCodec Header :=
    LawfulCodec.ofFields (β := Header) (fun h => (h.type, h.legacy_record_version, h.length))
      (fun h => ⟨h.1,h.2.1,h.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  unfold unprotect at opened
  split at opened
  · cases opened
  rename_i header payload decoded
  split at opened
  · cases opened
  rename_i size
  split at opened
  · cases opened
  rename_i allowed
  have kind : header.type = ContentType.application_data := by
    unfold headerAlert at allowed
    split at allowed
    · cases allowed
    rename_i ok
    exact List.mem_singleton.mp (Classical.byContradiction ok)
  have eq := (LawfulCodec.decode_eq_some_iff _ _ _).mp decoded
  have length : payload.length = header.length.toNat := Eq.symm (Classical.byContradiction size)
  refine ⟨header.legacy_record_version,payload,?_,length ▸ header.length.toNat_lt⟩
  rw [← eq, Recorder.as_plain length, kind]

public theorem protected_prefix (ok : ProtectedRecords sec seq raw frames)
    (more : Bytes) (fuel : raw.length < 5*(n+1)) :
    frames <+: read sec n seq (raw ++ more) := by
  induction ok generalizing n with
  | nil => exact List.nil_prefix
  | @ccs k rest msgs tail ih =>
    cases n with
    | zero => simp [plain] at fuel; omega
    | succ n =>
      simp only [plain,List.length_append,List.length_cons,List.length_nil] at fuel
      rw [List.append_assoc,read_step _ _ _ (by decide),
        ite_eq_right (by decide : (20 : ContentType) ≠ ContentType.application_data)]
      exact ih (by omega)
  | @record k one rest msgs inner _ iv opened _ _ ih =>
    obtain ⟨⟨version,payload,rfl,size⟩,success⟩ := packet opened
    simp only [plain,List.length_append,List.length_cons,List.length_nil] at fuel
    cases n with
    | zero => omega
    | succ n =>
      rw [List.append_assoc,read_step _ _ _ size,ite_eq_left rfl,success]
      obtain ⟨trailing,eq⟩ := ih (n := n) (by omega)
      exact ⟨trailing,by rw [List.append_assoc,eq]⟩

public theorem messages {clear messages encrypted : Bytes} (plainOK : ClearRecords clear messages)
    (records : ProtectedRecords sec 0 encrypted frames) (more : Bytes)
    (fuel : (clear ++ encrypted ++ more).length / 5 ≤ n) :
    frames <+: read sec n 0 (clear ++ encrypted ++ more) := by
  simp only [List.length_append] at fuel
  rw [List.append_assoc]
  induction plainOK generalizing n with
  | nil =>
    rw [List.nil_append]
    simp only [List.length_nil] at fuel
    exact protected_prefix records more (by omega)
  | @handshake version body rest msgs size _ ih =>
    simp only [plain,List.length_append,List.length_cons,List.length_nil] at fuel
    cases n with
    | zero => omega
    | succ n =>
      rw [List.append_assoc,read_step _ _ _ size,
        ite_eq_right (by decide : ContentType.handshake ≠ ContentType.application_data)]
      exact ih (by omega)
  | @other kind version body rest msgs allowed size _ ih =>
    have skip : kind ≠ ContentType.application_data := by
      rcases allowed with rfl|rfl <;> decide
    simp only [plain,List.length_append,List.length_cons,List.length_nil] at fuel
    cases n with
    | zero => omega
    | succ n =>
      rw [List.append_assoc,read_step _ _ _ size,ite_eq_right skip]
      exact ih (by omega)

end TlsAuthentication.Foundations.Authority.Stream
