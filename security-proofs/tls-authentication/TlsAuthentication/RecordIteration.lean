module

public import TlsAuthentication.RecordFrame
public import TlsAuthentication.Invariant
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Client
import all Partial
import all HostComp

/-! # The record loop during the initial handshake -/

namespace TlsAuthentication.Bridge
open Spec.TlsConn TlsAuthentication.Connect

variable {cfg : Config} {env : Env} {s t : State} {u : Unit}

/-- During the initial handshake there is no held post-handshake header to release. -/
private theorem append_frame {bytes : List UInt8} (outside : s.received.messagePosition = .outside)
    (h : Ok (liftM (appendHandshakeBytes bytes)) env s u t) : Frame s t := by
  obtain ⟨_, _, h⟩ := h
  cases h
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (match s.received.messagePosition with
    | .headerHeld => if bytes.isEmpty then .headerHeld else .outside
    | position => position) = s.received.messagePosition
  rw [outside]

private theorem no_app_data {bytes : List UInt8}
    (h : Ok (acceptApplicationData false bytes) env s u t) : False := by
  unfold acceptApplicationData at h
  obtain ⟨_, _, _, h⟩ := alert_bind h
  dsimp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, bad, _⟩ := alert_bind h
  exact alert_throw bad

/-- The read loop may stop at any boundary. It processes another record only while
the client is still waiting for a handshake message. After a completed handshake,
no later record in this call can change the established application secrets. -/
public theorem receive_records_good
    (drain : ∀ {env : Env} {s t : State} {u : Unit},
      Good cfg s → Ok drainMessages env s u t → Good cfg t)
    (hs : Good cfg s) (h : Ok (receiveRecords .handshake) env s u t) : Good cfg t := by
  unfold receiveRecords at h
  obtain ⟨_, _, read, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  obtain ⟨_, _, loop, h⟩ := alert_bind h
  obtain ⟨_, rfl⟩ := alert_pure h
  refine forIn_preserves (Good cfg) ?_ hs loop
  intro _ _ a _ b ha step
  obtain ⟨_, _, read, step⟩ := alert_bind step
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at step
  split at step
  · exact (alert_pure step).2 ▸ ha
  rename_i continuing
  have waiting : ∃ r, a.stage = .handshake r := by
    cases he : a.stage <;> simp [Reading.continues, he] at continuing ⊢
  obtain ⟨record, mid, take, step⟩ := alert_bind step
  have frame := read_frame take
  have hm := ha.frame_waiting frame waiting
  have waitMid : ∃ r, mid.stage = .handshake r := by rw [frame.stage]; exact waiting
  cases record with
  | none => exact (alert_pure step).2 ▸ hm
  | some record =>
    cases record with
    | dropped => exact (alert_pure step).2 ▸ hm
    | alert bytes =>
      obtain ⟨_, _, handle, step⟩ := alert_bind step
      obtain ⟨_, rfl⟩ := alert_pure step
      exact hm.frame_waiting (alert_frame handle) waitMid
    | applicationData bytes =>
      obtain ⟨_, _, app, _⟩ := alert_bind step
      exact (no_app_data app).elim
    | handshake bytes =>
      obtain ⟨_, _, add, step⟩ := alert_bind step
      have updated := hm.frame_waiting (append_frame hm.outside add) waitMid
      obtain ⟨_, _, messages, step⟩ := alert_bind step
      obtain ⟨_, rfl⟩ := alert_pure step
      exact drain updated messages

end TlsAuthentication.Bridge
