module

public import TlsAuthentication.Foundations.CaptureFlight
public import TlsAuthentication.Resume
import all TlsAuthentication.Connect
import all TlsAuthentication.Bridge
import all tls.Connection.State
import all tls.Connection.Driver
import all Partial
import all HostComp

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn

public abbrev Count := HostOp → Nat

variable {α β : Type} {ans : Answers} {n m : Count} {env : Env} {s t : State}

/-- Successful evaluation with the exact answers and both host request counters. -/
@[expose] public def At (ans : Answers) (n : Count) (p : AlertOp α) (env : Env)
    (s : State) (x : α) (t : State) (m : Count) : Prop :=
  (((p.run.run env).run s).run.runFrom ans n) = (.done (.ok x,t),m)

public theorem at_ok {p : AlertOp α} {x : α}
    (h : At ans n p env s x t m) : Bridge.Ok p env s x t :=
  ⟨ans,n,congrArg Prod.fst h⟩

public theorem split_at {p : PartialComp α} {f : α → PartialComp β} {y : β}
    (h : (p >>= f).run.runFrom ans n = (.done y,m)) :
    ∃ x i, p.run.runFrom ans n = (.done x,i) ∧ (f x).run.runFrom ans i = (.done y,m) := by
  change (p.run >>= fun r => match r with
    | .done x => (f x).run
    | .loops => HostComp.pure Partial.loops).runFrom ans n = _ at h
  rw [Connect.host_bind] at h
  cases hx : p.run.runFrom ans n with
  | mk result i =>
    rw [hx] at h
    cases result with
    | done x => exact ⟨x, i, rfl, h⟩
    | loops => cases h

public theorem at_bind {p : AlertOp α} {f : α → AlertOp β} {y : β}
    (h : At ans n (p >>= f) env s y t m) :
    ∃ x mid i, At ans n p env s x mid i ∧ At ans i (f x) env mid y t m := by
  change (((p.run.run env).run s >>= fun (x,mid) =>
    (((ExceptT.bindCont f x).run env).run mid)).run.runFrom ans n) = _ at h
  obtain ⟨⟨x,mid⟩, i, hp, hf⟩ := split_at h
  cases x with
  | ok x => exact ⟨x, mid, i, hp, hf⟩
  | error e => cases hf

end TlsAuthentication.Targets.Recorder
