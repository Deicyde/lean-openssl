module

public import TlsAuthentication.Connect
import all tls.Connection.State
import all Partial
import all HostComp

/-! # Successful alert operations in the connection driver -/

namespace TlsAuthentication.Bridge
open Spec Spec.TlsConn TlsAuthentication.Connect

variable {α β : Type} {env : Env} {s t : State}

@[expose] public def Ok (p : AlertOp α) (env : Env) (s : State) (x : α) (t : State) : Prop :=
  Reached p.run env s (.ok x) t

public theorem alert_bind {p : AlertOp α} {f : α → AlertOp β} {y : β}
    (h : Ok (p >>= f) env s y t) :
    ∃ x mid, Ok p env s x mid ∧ Ok (f x) env mid y t := by
  change Reached (p.run >>= ExceptT.bindCont f) env s (.ok y) t at h
  obtain ⟨z, mid, hp, hf⟩ := op_bind h
  cases z with
  | ok x => exact ⟨x, mid, hp, hf⟩
  | error e => cases (op_pure (x := Except.error e) hf).1

public theorem alert_pure {x y : α} (h : Ok (pure x) env s y t) : x = y ∧ s = t := by
  have e := pure_end (x := (Except.ok x, s)) (y := (Except.ok y, t)) h
  cases e
  exact ⟨rfl, rfl⟩

public theorem alert_get {x : State} (h : Ok get env s x t) : s = x ∧ s = t := by
  have e := pure_end (x := (Except.ok s, s)) (y := (Except.ok x, t)) h
  cases e
  exact ⟨rfl, rfl⟩

public theorem alert_modify {f : State → State} {u : Unit}
    (h : Ok (modify f) env s u t) : f s = t := by
  have e := pure_end (x := (Except.ok (), f s)) (y := (Except.ok u, t)) h
  exact (Prod.mk.inj e).2

public theorem alert_throw {e : Failure} {x : α} (h : Ok (throw e) env s x t) : False := by
  have eq := pure_end (x := (Except.error e, s)) (y := (Except.ok x, t)) h
  cases eq

end TlsAuthentication.Bridge
