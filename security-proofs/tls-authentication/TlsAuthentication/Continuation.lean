module

public import TlsAuthentication.Delivery
public import TlsAuthentication.RecordIteration
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.ClientComp

/-! # Preservation across the initial handshake, including suspensions -/

namespace TlsAuthentication.Bridge
open Spec.TlsConn

variable {cfg : Config} {s t : State} {env : Env} {u : Unit}

private theorem first_resume (hs : Good cfg s) (h : Ok (resume (handshake s.cfg)) env s u t) :
    Good cfg t := by
  rw [hs.config] at h
  obtain ⟨_, seg⟩ := resume_segment h
  exact segment_good seg hs.config hs.outside ⟨[], .stop, (by intro m mem; cases mem), .inl rfl⟩

private theorem receive_good (hs : Good cfg s) (h : Ok receiveHandshake env s u t) :
    Good cfg t := by
  unfold receiveHandshake at h
  obtain ⟨_, _, read, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at h
  split at h
  case' h_1 =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, read, h⟩ := alert_bind h
    obtain ⟨rfl, rfl⟩ := alert_get read
    obtain ⟨_, mid, resumed, rest⟩ := alert_bind h
    have good := first_resume hs resumed
  case' h_2 =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have rest := h
    have good := hs
  all_goals
    obtain ⟨seen, current, read, proceed⟩ := alert_bind rest
    obtain ⟨e, e'⟩ := alert_get read
    subst seen current
    split at proceed
    case' h_2 =>
      simp only [Bool.false_eq_true, ↓reduceIte] at proceed
      exact (alert_pure proceed).2 ▸ good
    rename_i receiver waiting
    simp only [↓reduceIte] at proceed
    obtain ⟨_, _, read, proceed⟩ := alert_bind proceed
    obtain ⟨rfl, rfl⟩ := alert_get read
    split at proceed
    · apply good.frame_waiting (drop_frame proceed)
      exact ⟨_, waiting⟩
    obtain ⟨_, _, loop, proceed⟩ := alert_bind proceed
    have kept := receive_records_good drain_good good loop
    obtain ⟨_, _, read, finish⟩ := alert_bind proceed
    obtain ⟨rfl, rfl⟩ := alert_get read
    split at finish <;> split at finish <;> first
      | exact (alert_pure finish).2 ▸ kept
      | rw [← alert_modify finish]
        exact kept.frame ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

/-- The initial connect schedule never holds a partial post-handshake message.
A successful continuation always runs the initial branch, including after WANT_READ. -/
public theorem continue_good (hs : Good cfg s) (h : Ok continueHandshake env s u t) :
    Good cfg t := by
  unfold continueHandshake at h
  obtain ⟨_, _, read, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  simp only [State.inMessage, hs.outside, Bool.false_eq_true, ↓reduceIte] at h
  exact receive_good hs h

end TlsAuthentication.Bridge
