module

public import TlsAuthentication.RecordLoop
import all tls.Records.Input
import all tls.Alerts
import all tls.Client
import all tls.Connection.State
import all Partial
import all HostComp

/-! # Fields preserved when the driver reads records and handles alerts -/

namespace TlsAuthentication.Bridge
open Spec.TlsConn TlsAuthentication.Connect

variable {env : Env} {s t : State} {u : Unit}

/-- Pure decoding and verification cannot change the connection state. -/
private theorem except_frame {α : Type} {a : Except Failure α} {x : α}
    (h : Ok (liftM a : AlertOp α) env s x t) : s = t := by
  cases a with
  | ok v => exact (alert_pure (x := v) h).2
  | error e => exact (alert_throw (e := e) h).elim

private theorem more_frame {α : Type} {r : Option α}
    (h : Ok (liftM (m := Op) (do
      modify ({ · with status.wantRead := true, transport.inputExhausted := true })
      return none)) env s r t) : Frame s t := by
  have e := pure_end (α := Except Failure (Option α) × State) (x := (Except.ok none,
    { s with status.wantRead := true, transport.inputExhausted := true }))
    (y := (Except.ok r, t)) h
  cases e
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem readWith_frame {α : Type} {accept : State → Fragment → Except Failure α}
    {r : Option α} (h : Ok (readWith accept) env s r t) : Frame s t := by
  unfold readWith at h
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  dsimp only at h
  split at h
  case' h_2 => exact more_frame h
  obtain ⟨_, _, check, h⟩ := alert_bind h
  obtain rfl := except_frame check
  split at h
  · exact more_frame h
  obtain ⟨_, _, changeState, h⟩ := alert_bind h
  obtain rfl := alert_modify changeState
  obtain ⟨⟨frag, keys⟩, _, opened, h⟩ := alert_bind h
  obtain rfl := except_frame opened
  obtain ⟨_, _, accepted, h⟩ := alert_bind h
  obtain rfl := except_frame accepted
  cases frag <;> dsimp only at h <;> split at h
  all_goals
    obtain ⟨_, _, modified, h⟩ := alert_bind h
    first
    | exact (alert_throw modified).elim
    | obtain rfl := alert_modify modified
      obtain ⟨_, rfl⟩ := alert_pure h
      exact ⟨rfl, rfl, rfl, rfl⟩

public theorem read_frame {r : Option RecordContent}
    (h : Ok readRecord env s r t) : Frame s t := by
  unfold readRecord at h
  exact readWith_frame h

public theorem drop_frame (h : Ok dropRecord env s u t) : Frame s t := by
  unfold dropRecord at h
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  dsimp only at h
  split at h
  · obtain ⟨_, _, bad, _⟩ := alert_bind h
    exact (alert_throw bad).elim
  · obtain rfl := alert_modify h
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  obtain ⟨result, mid, loop, h⟩ := alert_bind h
  have kept : Frame s mid := by
    refine forIn_preserves (Frame s) ?_ (Frame.refl s) loop
    intro _ _ a _ b ha step
    obtain ⟨frag, next, read, step⟩ := alert_bind step
    have before := ha.trans (readWith_frame read)
    cases frag with
    | none => exact (alert_pure step).2 ▸ before
    | some frag =>
      cases frag with
      | skipped => exact (alert_pure step).2 ▸ before
      | content type bytes =>
        dsimp only at step
        split at step
        · obtain ⟨_, _, modified, step⟩ := alert_bind step
          obtain rfl := alert_modify modified
          obtain ⟨_, rfl⟩ := alert_pure step
          exact before.trans ⟨rfl, rfl, rfl, rfl⟩
        · exact (alert_pure step).2 ▸ before
  split at h
  · exact (alert_pure h).2 ▸ kept
  · obtain rfl := alert_modify h
    exact kept.trans ⟨rfl, rfl, rfl, rfl⟩

private theorem choose_branch {α : Type} {x : α} {p q : AlertOp α} {c : Prop} [Decidable c]
    (h : Ok (if c then p else q) env s x t) : Ok p env s x t ∨ Ok q env s x t := by
  split at h
  · exact .inl h
  · exact .inr h

private theorem check_frame {bytes : List UInt8} {result : Option (ServerClose × Bool)}
    (h : Ok (checkAlert false bytes) env s result t) : Frame s t := by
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
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases choose_branch h with h | h
    · obtain ⟨_, rfl⟩ := alert_pure h
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases choose_branch h with h | h
    · obtain ⟨_, rfl⟩ := alert_pure h
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases choose_branch h with bad | h
    · obtain ⟨_, _, fail, _⟩ := alert_bind bad
      exact (alert_throw fail).elim
    rcases choose_branch h with bad | h
    · obtain ⟨_, _, fail, _⟩ := alert_bind bad
      exact (alert_throw fail).elim
    obtain ⟨_, rfl⟩ := alert_pure h
    exact ⟨rfl, rfl, rfl, rfl⟩

public theorem alert_frame {bytes : List UInt8}
    (h : Ok (receiveAlertRecord false bytes) env s u t) : Frame s t := by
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
      exact before.trans ⟨rfl, rfl, rfl, rfl⟩

end TlsAuthentication.Bridge
