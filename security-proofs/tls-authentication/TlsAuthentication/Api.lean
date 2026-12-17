module

public import TlsAuthentication.Invariant
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Client
import all Partial
import all HostComp

/-! # Preserving the handshake invariant across the initial client API

A failed attempt need not preserve the suspended handshake. The protocol either
returns successfully or marks the connection failed before the call can return.
An ordinary short read can leave a live handshake for the next call.
-/

namespace TlsAuthentication.Bridge
open Spec.TlsConn TlsAuthentication.Connect

variable {α β : Type} {cfg : Config} {env : Env} {s t : State}

private theorem api_get {x : State} (h : Reached get env s x t) : s = x ∧ s = t :=
  Prod.mk.inj (pure_end (x := (s, s)) (y := (x, t)) h)

private theorem api_modify {f : State → State} {u : Unit}
    (h : Reached (modify f) env s u t) : f s = t :=
  (Prod.mk.inj (pure_end (x := ((), f s)) (y := (u, t)) h)).2

/-- A failed operation can affect the record layer while writing an alert. Its stage
is failed regardless of whether the connection was already marked failed. -/
private theorem failed {reason : Failure} {u : Unit}
    (h : Reached (failConnection reason) env s u t) : t.stage = .failed := by
  unfold failConnection at h
  obtain ⟨first, mid, read, h⟩ := op_bind h
  obtain ⟨e, e'⟩ := api_get read
  subst first mid
  cases stage : s.stage <;> simp only [stage, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    first
    | exact (op_pure h).2 ▸ stage
    | obtain ⟨_, _, _, h⟩ := op_bind h
      unfold markFailed at h
      rw [← api_modify h]

/-- `call_bind` with the short-circuiting `none` branch retained. -/
private theorem call_cases {p : CallOp α} {f : α → CallOp β} {y : Option β}
    (h : Reached (p >>= f).run env s y t) :
    Reached p.run env s none t ∨
    ∃ x mid, Reached p.run env s (some x) mid ∧ Reached (f x).run env mid y t := by
  change Reached (p.run >>= fun z => match z with
    | some x => (f x).run
    | none => pure none) env s y t at h
  obtain ⟨x, mid, hp, hf⟩ := op_bind h
  cases x with
  | none => exact .inl ((op_pure (x := none) hf).2 ▸ hp)
  | some x => exact .inr ⟨x, mid, hp, hf⟩

private theorem call_get {f : State → CallOp α} {x : Option α}
    (h : Reached ((get : CallOp State) >>= f).run env s x t) : Reached (f s).run env s x t := by
  rcases call_cases h with stop | ⟨first, mid, read, rest⟩
  · cases pure_end (x := (some s, s)) (y := (none, t)) stop
  · have eq := pure_end (x := (some s, s)) (y := (some first, mid)) read
    cases eq
    exact rest

variable (keeps : ∀ {env : Env} {s t : State} {u : Unit},
    Good cfg s → Ok continueHandshake env s u t → Good cfg t)

include keeps in
private theorem attempt_safe {x : Option Unit} (hs : Good cfg s)
    (h : Reached (attempt continueHandshake).run env s x t) : Safe cfg t := by
  unfold attempt at h
  obtain ⟨res, mid, step, h⟩ := op_bind h
  cases res with
  | error reason =>
    obtain ⟨_, last, fail, stop⟩ := op_bind h
    exact .inl ((op_pure stop).2 ▸ failed fail)
  | ok result =>
    exact .inr ((op_pure h).2 ▸ keeps hs step)

include keeps in
private theorem complete_safe {x : Option Unit} (hs : Good cfg s)
    (h : Reached completeHandshake.run env s x t) : Safe cfg t := by
  unfold completeHandshake at h
  rcases call_cases h with stop | ⟨_, mid, resumed, h⟩
  · exact attempt_safe keeps hs stop
  have alive := attempt_safe keeps hs resumed
  have h := call_get h
  unfold guard at h
  split at h
  · exact (op_pure (x := some ()) h).2 ▸ alive
  · exact (op_pure (x := none) h).2 ▸ alive

include keeps in
private theorem connect_safe {x : Option Result} (hs : Good cfg s)
    (h : Reached connect.run env s x t) : Safe cfg t := by
  unfold connect at h
  have h := call_get h
  dsimp only at h
  split at h
  · exact .inr ((op_pure (x := some (Result.ret 1)) h).2 ▸ hs)
  rcases call_cases h with stop | ⟨_, mid, clear, h⟩
  · cases pure_end (x := (some (), ({ s with status.wantRead := false } : State))) (y := (none, t)) stop
  have cleared := pure_end (x := (some (), ({ s with status.wantRead := false } : State)))
    (y := (some (), mid)) clear
  have good : Good cfg mid := by
    rw [← (Prod.mk.inj cleared).2]
    exact hs.frame ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
  rcases call_cases h with stop | ⟨_, _, completed, h⟩
  · exact complete_safe keeps good stop
  exact (op_pure (x := some (Result.ret 1)) h).2 ▸ complete_safe keeps good completed

include keeps in
private theorem run_connect_safe {r : Result} (hs : Safe cfg s)
    (h : Reached (execute .connect) env s r t) : Safe cfg t := by
  unfold execute runCall at h
  obtain ⟨first, mid, read, h⟩ := op_bind h
  obtain ⟨e, e'⟩ := api_get read
  subst first mid
  obtain ⟨_, started, set, h⟩ := op_bind h
  have new := api_modify set
  have same : Frame s started := by rw [← new]; exact ⟨rfl, rfl, rfl, rfl⟩
  have alive := hs.frame same (by rw [← new]) (by rw [← new])
  split at h
  · exact (op_pure h).2 ▸ alive
  · rename_i notFailed
    have good : Good cfg started := by
      rcases alive with failed | good
      · rw [same.stage] at failed
        rw [failed] at notFailed
        exact (notFailed rfl).elim
      · exact good
    obtain ⟨_, _, body, h⟩ := op_bind h
    exact (op_pure h).2 ▸ connect_safe keeps good body

private theorem api_read {n : Nat} {r : Result} (hs : Safe cfg s)
    (h : Reached (bioRead n) env s r t) : Safe cfg t := by
  unfold bioRead at h
  split at h
  · exact (op_pure h).2 ▸ hs
  obtain ⟨first, mid, read, h⟩ := op_bind h
  obtain ⟨e, e'⟩ := api_get read
  subst first mid
  dsimp only at h
  split at h
  · exact (op_pure h).2 ▸ hs
  obtain ⟨_, _, changed, h⟩ := op_bind h
  rw [← (op_pure h).2, ← api_modify changed]
  exact hs.frame ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

include keeps in
private theorem api_safe {r : Result} (cmd : Experiment.Command) (hs : Safe cfg s)
    (h : Reached (execute cmd.call) env s r t) : Safe cfg t := by
  cases cmd with
  | connect => exact run_connect_safe keeps hs h
  | drain n => exact api_read (n := n) hs h
  | getError ret =>
    unfold Experiment.Command.call execute at h
    obtain ⟨_, _, read, h⟩ := op_bind h
    rw [← (op_pure h).2, ← (api_get read).2]
    exact hs
  | feed bytes =>
    unfold Experiment.Command.call execute bioWrite at h
    obtain ⟨_, _, changed, h⟩ := op_bind h
    rw [← (op_pure h).2, ← api_modify changed]
    exact hs.frame ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

/-- One step of the original TLS API preserves the live handshake invariant or
leaves a terminally failed connection. No success assumption is made on the result. -/
public theorem safe_step {cfg : Config} {address : Vector UInt8 4} {s t : State}
    {answers : Spec.Answers} {r : Result}
    (keeps : ∀ {env : Env} {s t : State} {u : Unit},
      Good cfg s → Ok continueHandshake env s u t → Good cfg t)
    (cmd : Experiment.Command) (hs : Safe cfg s)
    (h : (step address s cmd.call).run.run answers = .done (t,r)) : Safe cfg t := by
  have run : Ends (step address s cmd.call) (t, r) := ⟨answers, fun _ => 0, h⟩
  unfold step at run
  obtain ⟨_, _, run⟩ := split_bind run
  obtain ⟨⟨result, last⟩, body, run⟩ := split_bind run
  have eq := pure_end (x := (last, result)) run
  cases eq
  exact api_safe keeps cmd hs body

end TlsAuthentication.Bridge
