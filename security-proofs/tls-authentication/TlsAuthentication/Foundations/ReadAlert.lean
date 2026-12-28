module

public import TlsAuthentication.Foundations.ReadTypes
import all tls.Alerts
import all tls.Client
import all tls.Connection.State
import all Partial
import all HostComp

/-! # Alert processing preserves the complete record-input frame -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Bridge

variable {env : Env} {s t : State} {u : Unit}

private theorem choose_branch {α : Type} {x : α} {p q : AlertOp α} {c : Prop} [Decidable c]
    (h : Ok (if c then p else q) env s x t) : Ok p env s x t ∨ Ok q env s x t := by
  split at h
  · exact .inl h
  · exact .inr h

private theorem check_frame {bytes : List UInt8} {result : Option (ServerClose × Bool)}
    (h : Ok (checkAlert false bytes) env s result t) : ReadFrame s t [] ∧ t.records.readKeys = s.records.readKeys := by
  unfold checkAlert at h
  obtain ⟨_, _, read, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at h
  rcases choose_branch h with bad | h
  · obtain ⟨_, _, fail, _⟩ := alert_bind bad
    exact (alert_throw fail).elim
  split at h
  case' h_2 => exact (alert_throw h).elim
  rcases choose_branch h with h | h
  case' inl =>
    obtain ⟨_, _, changed, h⟩ := alert_bind h
    obtain rfl := alert_modify changed
    rcases choose_branch h with bad | h
    · obtain ⟨_, _, fail, _⟩ := alert_bind bad
      exact (alert_throw fail).elim
  all_goals
    rcases choose_branch h with h | h
    · obtain ⟨_, rfl⟩ := alert_pure h
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    rcases choose_branch h with h | h
    · obtain ⟨_, rfl⟩ := alert_pure h
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    rcases choose_branch h with h | h
    · obtain ⟨_, rfl⟩ := alert_pure h
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    rcases choose_branch h with bad | h
    · obtain ⟨_, _, fail, _⟩ := alert_bind bad
      exact (alert_throw fail).elim
    rcases choose_branch h with bad | h
    · obtain ⟨_, _, fail, _⟩ := alert_bind bad
      exact (alert_throw fail).elim
    obtain ⟨_, rfl⟩ := alert_pure h
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

public theorem alert_input {bytes : List UInt8}
    (h : Ok (receiveAlertRecord false bytes) env s u t) : ReadFrame s t [] ∧ t.records.readKeys = s.records.readKeys := by
  unfold receiveAlertRecord at h
  obtain ⟨result, mid, check, h⟩ := alert_bind h
  have before := check_frame check
  cases result with
  | none => exact (alert_pure h).2 ▸ before
  | some pair =>
    obtain ⟨close, fatal⟩ := pair
    obtain ⟨_, _, modified, h⟩ := alert_bind h
    obtain rfl := alert_modify modified
    cases fatal with
    | true => exact (alert_throw (e := .silent) h).elim
    | false =>
      obtain ⟨_, rfl⟩ := alert_pure h
      exact ⟨before.1.trans (more := []) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,before.2⟩

end TlsAuthentication.Targets.Recorder
