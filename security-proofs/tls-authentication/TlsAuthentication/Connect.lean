module

public import tls.Connection
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all Partial
import all HostComp

/-! # Interpreting a successful connection result in the TLS specification -/

namespace TlsAuthentication
open Spec Spec.TlsConn

namespace Connect

variable {α β : Type}

/-- Split the host interaction at a bind, carrying every request counter forward. -/
private theorem host_bind (a : Answers) (n : HostOp → Nat)
    (p : HostComp α) (f : α → HostComp β) :
    (p >>= f).runFrom a n =
      (f (p.runFrom a n).1).runFrom a (p.runFrom a n).2 := by
  change (HostComp.bind p f).runFrom a n = _
  induction p generalizing n with
  | pure x => rfl
  | call op next ih =>
    rw [HostComp.bind, HostComp.runFrom, HostComp.runFrom]
    exact ih _ _

@[expose] public def Ends (p : PartialComp α) (x : α) : Prop :=
  ∃ (a : Answers) (n : HostOp → Nat), (p.run.runFrom a n).1 = .done x

public theorem split_bind {p : PartialComp α} {f : α → PartialComp β} {y : β}
    (h : Ends (p >>= f) y) : ∃ x, Ends p x ∧ Ends (f x) y := by
  obtain ⟨a, n, h⟩ := h
  change ((p.run >>= fun r => match r with
    | .done x => (f x).run
    | .loops => HostComp.pure Partial.loops).runFrom a n).1 = .done y at h
  rw [host_bind] at h
  cases hx : (p.run.runFrom a n).1 with
  | loops => rw [hx] at h; cases h
  | done x =>
    rw [hx] at h
    exact ⟨x, ⟨a, n, hx⟩, ⟨a, _, h⟩⟩

public theorem pure_end {x y : α} (h : Ends (pure x) y) : x = y := by
  obtain ⟨a, n, e⟩ := h
  exact Partial.done.inj (show Partial.done x = .done y from e)

@[expose] public def Reached (p : Op α) (env : Env) (st : State) (x : α) (last : State) : Prop :=
  Ends ((p.run env).run st) (x, last)

variable {env : Env} {st last : State}

public theorem op_bind {p : Op α} {f : α → Op β} {y : β}
    (h : Reached (p >>= f) env st y last) :
    ∃ x mid, Reached p env st x mid ∧ Reached (f x) env mid y last := by
  change Ends (((p.run env).run st) >>= fun (x, mid) => ((f x).run env).run mid) (y, last) at h
  obtain ⟨⟨x, mid⟩, hp, hf⟩ := split_bind h
  exact ⟨x, mid, hp, hf⟩

public theorem op_pure {x y : α} (h : Reached (pure x) env st y last) :
    x = y ∧ st = last :=
  Prod.mk.inj (pure_end (x := (x, st)) (y := (y, last)) h)

public theorem call_bind {p : CallOp α} {f : α → CallOp β} {y : β}
    (h : Reached (p >>= f).run env st (some y) last) :
    ∃ x mid, Reached p.run env st (some x) mid ∧ Reached (f x).run env mid (some y) last := by
  change Reached (p.run >>= fun z => match z with
    | some x => (f x).run
    | none => pure none) env st (some y) last at h
  obtain ⟨x, mid, hp, hf⟩ := op_bind h
  cases x with
  | none =>
    have e := op_pure (x := none) hf
    cases e.1
  | some x => exact ⟨x, mid, hp, hf⟩

private theorem handshake_success
    (h : Reached completeHandshake.run env st (some ()) last) :
    last.handshakeDone = true := by
  unfold completeHandshake at h
  obtain ⟨_, mid, _, h⟩ := call_bind h
  obtain ⟨seen, after, read, h⟩ := call_bind h
  have eq := pure_end (x := (some mid, mid)) (y := (some seen, after)) read
  cases eq
  unfold guard at h
  split at h
  · rename_i completed
    have e := op_pure (x := some ()) h
    exact e.2 ▸ completed
  · have e := op_pure (x := none) h
    cases e.1

private theorem connect_body_success
    (h : Reached connect.run env st (some (.ret 1)) last) :
    last.handshakeDone = true := by
  unfold connect at h
  obtain ⟨seen, after, read, h⟩ := call_bind h
  have eq := pure_end (x := (some st, st)) (y := (some seen, after)) read
  cases eq
  dsimp only at h
  split at h
  · rename_i completed
    have e := op_pure (x := some (Result.ret 1)) h
    exact e.2 ▸ completed
  · obtain ⟨_, _, _, h⟩ := call_bind h
    obtain ⟨_, mid, endRun, h⟩ := call_bind h
    have e := op_pure (x := some (Result.ret 1)) h
    exact e.2 ▸ handshake_success endRun

private theorem execute_success
    (h : Reached (execute .connect) env st (.ret 1) last) :
    last.handshakeDone = true := by
  unfold execute runCall at h
  obtain ⟨_, _, _, h⟩ := op_bind h
  obtain ⟨_, _, _, h⟩ := op_bind h
  split at h
  · have e := (op_pure h).1
    contradiction
  · obtain ⟨result, _, body, h⟩ := op_bind h
    obtain ⟨hr, rfl⟩ := op_pure h
    cases result with
    | none => contradiction
    | some result =>
      change result = .ret 1 at hr
      subst result
      exact connect_body_success body

end Connect

open Connect

/-- Any successful `connect` result leaves the specification connected, including repeated
calls on an established session. This is a postcondition, not a claim of a fresh handshake. -/
public theorem connect_success {address : Vector UInt8 4} {st after : State} {answers : Answers}
    (h : (step address st .connect).run.run answers = .done (after, .ret 1)) :
    after.handshakeDone = true ∧ after.stage = .connected := by
  have run : Ends (step address st .connect) (after, .ret 1) := ⟨answers, fun _ => 0, h⟩
  unfold step at run
  obtain ⟨_, _, run⟩ := split_bind run
  obtain ⟨⟨result, last⟩, body, run⟩ := split_bind run
  have eq := pure_end (x := (last, result)) run
  cases eq
  have done := execute_success body
  refine ⟨done, ?_⟩
  unfold State.handshakeDone at done
  cases hstage : after.stage <;> simp [hstage] at done ⊢

end TlsAuthentication
