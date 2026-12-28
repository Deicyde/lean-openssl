module

public import TlsAuthentication.Foundations.ReadOpen
public import TlsAuthentication.Foundations.ReadAlert
import all TlsAuthentication.Foundations.ReadPhysical
import all TlsAuthentication.Foundations.ReadOpen
import all tls.Connection.State
import all tls.Records.Protection
import all tls.Records.Keys
import all tls.Records.Input
import all tls.Wire

/-! # Successive reads account for the original clear or protected record -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.Tlsrecord Bridge

variable {env : Env} {s t : State} {h : Header} {bytes : Bytes} {item : RecordContent}
  {keys : Option TrafficKeys} {fragment : Fragment}

private theorem opened_step (len : bytes.length = h.length.toNat)
    (checked : checkHeader s.records h = .ok ())
    (opened : openFragment s.records h bytes = .ok (fragment,keys))
    (accepted : deliver s fragment = .ok item)
    (noApp : ∀ xs, some item ≠ some (.applicationData xs)) :
    ReadStep s.records.readKeys keys (Codec.encode h ++ bytes) (readBytes (some item)) := by
  unfold openFragment at opened
  split at opened
  · rename_i drop
    split at opened
    · cases opened
    rename_i one
    cases opened
    cases accepted
    apply skipped (beq_iff_eq.mp (Bool.and_eq_true_iff.mp drop).1) len _ checked
    simpa using one
  split at opened
  case' h_2 =>
    rename_i clear
    have empty : s.records.readKeys = none := by
      cases r : s.records.readKeys with
      | none => rfl
      | some k => exact (clear k r).elim
    cases opened
    rw [empty]
    exact .clear (plaintext len empty accepted)
  rename_i k keyed
  split at opened
  · rename_i iv
    cases dec : unprotect k.secret.suite k.key k.iv iv k.seq (Codec.encode h ++ bytes) with
    | error e => rw [dec] at opened; cases opened
    | ok inner =>
      rw [dec] at opened
      cases opened
      rw [keyed]
      exact encrypted keyed dec accepted noApp
  · cases opened

/-- Partial input consumes zero bytes. For a complete record, the same
prefix of the actual queue is decoded or authenticated under the read keys.
Application data is separately rejected by the handshake driver. -/
public theorem read_input {r : Option RecordContent}
    (h : Ok readRecord env s r t) (noApp : ∀ xs, r ≠ some (.applicationData xs)) :
    ∃ raw, ReadFrame s t raw ∧ ReadStep s.records.readKeys t.records.readKeys raw (readBytes r) ∧
      t.receivedClose = s.receivedClose := by
  change Ok (readWith deliver) env s r t at h
  obtain ⟨raw, frame, shut, result⟩ := raw_read h
  refine ⟨raw, frame, ?_, shut⟩
  rcases result with ⟨rfl,rfl,same⟩ | ⟨hd,body,frag,item,rfl,rfl,len,checked,opened,accepted⟩
  · rw [same]
    exact ReadStep.refl _
  · exact opened_step len checked opened accepted noApp

end TlsAuthentication.Targets.Recorder
