module

public import TlsAuthentication.Foundations.ReadPhysical
import all TlsAuthentication.Foundations.ReadPhysical
import all TlsAuthentication.Foundations.Framing
import all tls.Connection.State
import all tls.Records.Input
import all tls.Records.Keys
import all tls.Records.Protection
import all tls.Wire
import all tls.Wire.Presentation
import all Endian

/-! # Reading through the clear and protected epochs without reserializing the record -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.Tlsrecord Bridge

variable {env : Env} {s t : State} {h : Header} {bytes : Bytes} {item : RecordContent}
  {keys : Option TrafficKeys} {fragment : Fragment}

/-- The original readRecord acceptance continuation, named here to reason
about its check separately from the physical operation. -/
private def deliver (st : State) (frag : Fragment) : Except Failure RecordContent := do
  let .content type bytes := frag | return .dropped
  if type == ContentType.handshake then return .handshake bytes
  if type == ContentType.alert then return .alert bytes
  if st.records.readKeys.isSome then return .applicationData bytes
  if type == ContentType.change_cipher_spec && bytes.isEmpty
      && st.received.handshakeBytes.length < 4 then return .dropped
  throw (.alert AlertDescription.unexpected_message)

private theorem as_plain (len : bytes.length = h.length.toNat) :
    Codec.encode h ++ bytes = plain h.type h.legacy_record_version bytes := by
  change [h.type] ++ (Codec.encode h.legacy_record_version ++ Codec.encode h.length)
    ++ bytes = _
  rw [Foundations.Framing.encode16, Foundations.Framing.encode16, plain, len]
  rfl

private theorem sequence {k : TrafficKeys} {iv : 8 ≤ k.iv.length}
    {raw : Bytes} {inner : TLSInnerPlaintext}
    (opened : unprotect k.secret.suite k.key k.iv iv k.seq raw = .ok inner) :
    k.seq.toNat < 2^64 - 1 := by
  have diff : k.seq ≠ lastSequenceNumber := by
    intro eq
    unfold unprotect at opened
    rw [eq] at opened
    split at opened
    · cases opened
    split at opened
    · cases opened
    split at opened
    · cases opened
    split at opened
    · cases opened
    rw [ite_eq_left rfl] at opened
    cases opened
  apply Classical.byContradiction
  intro bad
  have top : lastSequenceNumber.toNat = 2^64 - 1 := rfl
  have bound : k.seq.toNat < 2^64 := k.seq.toNat_lt
  exact diff (UInt64.toNat_inj.mp (by omega))

private theorem version {r : RecordLayer} (keyed : r.readKeys.isSome = true)
    (checked : checkHeader r h = .ok ()) : h.legacy_record_version = ProtocolVersion.tls1_2 := by
  unfold checkHeader at checked
  rw [ite_eq_left keyed] at checked
  dsimp only at checked
  split at checked
  · cases checked
  rename_i none
  generalize ([ContentType.application_data] ++ _) = permitted at none
  unfold headerAlert at none
  split at none
  · contradiction
  split at none
  · contradiction
  exact Classical.byContradiction (by assumption)

private theorem skipped (flag : h.type = ContentType.change_cipher_spec)
    (len : bytes.length = h.length.toNat) (one : bytes = [1])
    (checked : checkHeader s.records h = .ok ()) :
    ReadStep s.records.readKeys s.records.readKeys (Codec.encode h ++ bytes) [] := by
  rw [as_plain len, flag, one]
  cases keys : s.records.readKeys with
  | none =>
    exact .clear (by
      simpa using ClearRecords.other (kind := ContentType.change_cipher_spec)
        (version := h.legacy_record_version) (body := [1]) (Or.inr rfl) (by decide) .nil)
  | some k =>
    rw [version (by rw [keys]; rfl) checked]
    obtain ⟨sec, seq⟩ := k
    have small : seq.toNat < 2^64 := seq.toNat_lt
    simpa [ContentType.change_cipher_spec] using ReadStep.secure (secret := sec)
      (raw := plain 20 ProtocolVersion.tls1_2 [1]) (bytes := []) small small
      (fun _ _ tail => .ccs tail)

private theorem plaintext (len : bytes.length = h.length.toNat)
    (clear : s.records.readKeys = none)
    (accepted : deliver s (.content h.type bytes) = .ok item) :
    ClearRecords (Codec.encode h ++ bytes) (readBytes (some item)) := by
  have lt : bytes.length < 65536 := by rw [len]; exact h.length.toNat_lt
  rw [as_plain len]
  unfold deliver at accepted
  dsimp only at accepted
  split at accepted
  · rename_i tag
    cases accepted
    rw [beq_iff_eq.mp tag]
    simpa [readBytes] using ClearRecords.handshake (version := h.legacy_record_version)
      (body := bytes) lt .nil
  split at accepted
  · rename_i tag
    cases accepted
    rw [beq_iff_eq.mp tag]
    simpa [readBytes] using ClearRecords.other (version := h.legacy_record_version)
      (kind := ContentType.alert) (body := bytes) (Or.inl rfl) lt .nil
  rw [clear] at accepted
  split at accepted
  · contradiction
  split at accepted
  · rename_i drop
    cases accepted
    have tag := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp drop).1).1
    rw [tag]
    simpa [readBytes] using ClearRecords.other (version := h.legacy_record_version)
      (kind := ContentType.change_cipher_spec) (body := bytes) (Or.inr rfl) lt .nil
  cases accepted

private theorem encrypted {k : TrafficKeys} {iv : 8 ≤ k.iv.length}
    {raw : Bytes} {inner : TLSInnerPlaintext} (keyed : s.records.readKeys = some k)
    (opened : unprotect k.secret.suite k.key k.iv iv k.seq raw = .ok inner)
    (accepted : deliver s (.content inner.type inner.content) = .ok item)
    (noApp : ∀ xs, some item ≠ some (.applicationData xs)) :
    ReadStep (some k) (some { k with seq := k.seq + 1 }) raw (readBytes (some item)) := by
  have allowed : (inner.type = ContentType.handshake ∨ inner.type = ContentType.alert) ∧
      readBytes (some item) = (if inner.type = ContentType.handshake then inner.content else []) := by
    unfold deliver at accepted
    dsimp only at accepted
    split at accepted
    · rename_i tag
      cases accepted
      exact ⟨Or.inl (beq_iff_eq.mp tag), (ite_eq_left (beq_iff_eq.mp tag)).symm⟩
    rename_i other
    split at accepted
    · rename_i tag
      cases accepted
      exact ⟨Or.inr (beq_iff_eq.mp tag), (ite_eq_right (fun eq => other (beq_iff_eq.mpr eq))).symm⟩
    rw [keyed] at accepted
    split at accepted
    · cases accepted; exact (noApp _ rfl).elim
    · contradiction
  have small := sequence opened
  rw [allowed.2]
  have step := ReadStep.secure (secret := k.secret) (seq := k.seq.toNat) (next := k.seq.toNat+1)
    (raw := raw) (bytes := if inner.type = ContentType.handshake then inner.content else [])
    (by omega) (by omega) (fun _ _ tail => ProtectedRecords.record (inner := inner)
      small iv (by rw [UInt64.ofNat_toNat]; exact opened) allowed.1 tail)
  simpa [UInt64.ofNat_add] using step

end TlsAuthentication.Targets.Recorder
