module

public import TlsAuthentication.Bridge
public import TlsAuthentication.Driver
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Output
import all tls.Records.Keys
import all tls.ClientComp
import all tls.Wire
import all Partial
import all HostComp

/-! # One uninterrupted segment of the record driver

A segment begins at the initial handshake or a receive continuation, performs zero
or more real driver actions and ends at the next suspended receive or completion.
-/

namespace TlsAuthentication.Bridge
open Spec Spec.TlsConn Spec.Tlsext TlsAuthentication.Connect

/-- Public name for the driver's internal action interpreter. -/
public def action (op : ClientAction) : AlertOp op.Result := runAction op

public inductive Segment (env : Env) : ClientComp Unit → State → Trace → State → Prop where
  | done {s} : Segment env (.pure ()) s [] {s with stage := .connected}
  | wait {types next s} :
      Segment env (.awaitMessage types next) s [] {s with stage := .handshake ⟨types,next⟩}
  | act {op : ClientAction} {next s mid t xs} (r : op.Result)
      (h : Ok (action op) env s r mid) (rest : Segment env (next r) mid xs t) :
      Segment env (.action op next) s (.action op r :: xs) t

variable {env : Env} {p : ClientComp Unit} {s t : State} {u : Unit} {xs : Trace}

private theorem until_segment (h : Ok (runUntilReceive p) env s u t) :
    ∃ xs, Segment env p s xs t := by
  induction p generalizing s with
  | pure x =>
    cases x
    rw [runUntilReceive] at h
    obtain rfl := alert_modify h
    exact ⟨[], .done⟩
  | awaitMessage types next _ =>
    rw [runUntilReceive] at h
    obtain rfl := alert_modify h
    exact ⟨[], .wait⟩
  | action op next ih =>
    rw [runUntilReceive] at h
    obtain ⟨r, mid, step, rest⟩ := alert_bind h
    obtain ⟨steps, segment⟩ := ih r rest
    exact ⟨_, .act r step segment⟩
  | abort e =>
    rw [runUntilReceive] at h
    exact (alert_throw h).elim
  | loops =>
    rw [runUntilReceive] at h
    obtain ⟨_, _, bad⟩ := h
    cases bad

private theorem try_ok {body : AlertOp Unit} {handler : Failure → AlertOp Unit}
    (h : Ok (tryCatch body handler) env s u t)
    (onError : ∀ e mid, Ok (handler e) env mid u t → False) : Ok body env s u t := by
  change Reached (ExceptT.tryCatch body handler).run env s (.ok u) t at h
  unfold ExceptT.tryCatch ExceptT.run at h
  obtain ⟨z, mid, hp, hf⟩ := op_bind h
  cases z with
  | ok x =>
    obtain ⟨eq, rfl⟩ := op_pure (x := Except.ok x) hf
    cases eq
    exact hp
  | error e => exact (onError e mid hf).elim

/-- Success can only come from the main program. The RNG rollback handler rethrows. -/
public theorem resume_segment (h : Ok (resume p) env s u t) :
    ∃ xs, Segment env p s xs t := by
  unfold resume at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  apply until_segment (u := u)
  refine try_ok res ?_
  intro e mid failed
  obtain ⟨_, _, _, bad⟩ := alert_bind failed
  exact alert_throw bad

private theorem read_action {sec : Secret}
    (h : Ok (action (.setReadKeys sec)) env s u t) :
    {s with records.readKeys := some { secret := sec }, records.emptyRecords := 0} = t := by
  exact alert_modify (f := fun st => {st with records.readKeys := some { secret := sec },
                                               records.emptyRecords := 0}) h

private theorem write_action {sec : Secret}
    (h : Ok (action (.setWriteKeys sec)) env s u t) :
    {s with records.writeKeys := some { secret := sec }} = t := by
  exact alert_modify (f := fun st => {st with records.writeKeys := some { secret := sec }}) h

private theorem step_head {op : ClientAction} {r : op.Result}
    (h : Segment env p s (.action op r :: xs) t) :
    ∃ mid q, Ok (action op) env s r mid ∧ Segment env q mid xs t := by
  cases h with
  | act _ step rest => exact ⟨_, _, step, rest⟩

private theorem after_two {w : Flight} (h : Segment env p s w.install t) :
    t.records.readKeys.map TrafficKeys.secret = some w.completed.serverApplicationSecret ∧
      t.records.writeKeys.map TrafficKeys.secret = some w.completed.clientApplicationSecret := by
  obtain ⟨_, _, hr, rest⟩ := step_head h
  obtain ⟨_, _, hw, finish⟩ := step_head rest
  obtain rfl := read_action hr
  obtain rfl := write_action hw
  cases finish <;> exact ⟨rfl, rfl⟩

public theorem Segment.installs {w : Flight} (h : Segment env p s xs t)
    (suffix : w.install <:+ xs) :
    t.records.readKeys.map TrafficKeys.secret = some w.completed.serverApplicationSecret ∧
      t.records.writeKeys.map TrafficKeys.secret = some w.completed.clientApplicationSecret := by
  obtain ⟨pre, rfl⟩ := suffix
  induction pre generalizing p s with
  | nil => exact after_two h
  | cons x pre ih =>
    rw [List.cons_append] at h
    cases h with
    | act _ _ rest => exact ih rest

private def Preserved (s t : State) : Prop :=
  t.cfg = s.cfg ∧ t.events = s.events ∧ t.received = s.received

private theorem Preserved.trans {m : State} (first : Preserved s m) (last : Preserved m t) :
    Preserved s t :=
  ⟨last.1.trans first.1, last.2.1.trans first.2.1, last.2.2.trans first.2.2⟩

private theorem append_frame {bytes : List UInt8}
    (h : appendRecord ContentType.handshake none s bytes = some t) : Preserved s t := by
  unfold appendRecord at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · cases h
    exact ⟨rfl, rfl, rfl⟩

private theorem flight_frame {messages : List (List UInt8)}
    (h : messages.foldlM (appendRecord ContentType.handshake none) s = some t) :
    Preserved s t := by
  induction messages generalizing s with
  | nil =>
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | cons m ms ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_, step, rest⟩ := Option.bind_eq_some_iff.mp h
    exact (append_frame step).trans (ih rest)

private theorem send_frame {messages : List (List UInt8)}
    (h : Ok (writeHandshakeFlight messages) env s u t) : Preserved s t := by
  unfold writeHandshakeFlight at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · rename_i next eq
    have e := pure_end (x := (Except.ok (), next)) (y := (Except.ok u, t)) res
    cases e
    exact flight_frame eq
  · exact (alert_throw res).elim

private theorem change_frame (h : Ok writeChangeCipherSpec env s u t) : Preserved s t := by
  unfold writeChangeCipherSpec at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · obtain ⟨_, rfl⟩ := alert_pure res
    exact ⟨rfl, rfl, rfl⟩
  · let bytes := plaintext ContentType.change_cipher_spec ProtocolVersion.tls1_2 [1]
    let sent := {s with transport.output := s.transport.output ++ bytes,
                        records.sentChangeCipherSpec := true}
    have e := pure_end (x := (Except.ok (), sent)) (y := (Except.ok u, t)) res
    rw [← (Prod.mk.inj e).2]
    exact ⟨rfl, rfl, rfl⟩

private theorem update_frame {requested : Bool}
    (h : Ok (updateReadKeys requested) env s u t) : Preserved s t := by
  unfold updateReadKeys at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · rename_i keys _
    obtain ⟨_, _, readKeys, rest⟩ := alert_bind res
    obtain rfl := read_action (sec := keys.next.secret) readKeys
    obtain rfl := alert_modify rest
    exact ⟨rfl, rfl, rfl⟩
  · exact (alert_throw res).elim

private theorem lifted_frame {α : Type} {p : HostComp α} {x : α}
    (h : Ok (liftM p) env s x t) : s = t := by
  change Reached ((liftM p : Op α) >>= fun y => pure (Except.ok y : Except Failure α)) env s (Except.ok x) t at h
  obtain ⟨_, mid, hp, rest⟩ := op_bind h
  obtain ⟨_, rfl⟩ := op_pure rest
  change Ends (((liftM p : PartialComp α) >>= fun y => pure (y, s))) _ at hp
  obtain ⟨_, _, hp⟩ := split_bind hp
  exact (Prod.mk.inj (pure_end hp)).2

private theorem draw_frame {source : RandomSource} {count : Nat} {bytes : List UInt8}
    (h : Ok (action (.draw source count)) env s bytes t) : Preserved s t := by
  unfold action runAction at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  obtain ⟨seen, mid, getEnv, res⟩ := alert_bind res
  have eq := pure_end (x := (Except.ok env, s)) (y := (Except.ok seen, mid)) getEnv
  cases eq
  obtain ⟨reply, _, drawn, res⟩ := alert_bind res
  obtain rfl := lifted_frame drawn
  split at res
  · obtain ⟨_, _, update, ret⟩ := alert_bind res
    obtain rfl := alert_modify update
    obtain ⟨_, rfl⟩ := alert_pure ret
    exact ⟨rfl, rfl, rfl⟩
  · exact (alert_throw res).elim

private theorem action_frame {op : ClientAction} {x : op.Result}
    (h : Ok (action op) env s x t) : Preserved s t := by
  cases op with
  | send messages => exact send_frame h
  | sendChangeCipherSpec => exact change_frame h
  | setReadKeys sec =>
    obtain rfl := read_action h
    exact ⟨rfl, rfl, rfl⟩
  | setWriteKeys sec =>
    obtain rfl := write_action h
    exact ⟨rfl, rfl, rfl⟩
  | updateReadKeys req => exact update_frame h
  | draw source count => exact draw_frame h
  | now =>
    have e := pure_end (x := (Except.ok env.now, s)) (y := (Except.ok x, t)) h
    cases e
    exact ⟨rfl, rfl, rfl⟩

/-- Actions performed between receives leave the configuration, event history and
buffered incoming messages untouched. -/
public theorem Segment.frame (h : Segment env p s xs t) :
    t.cfg = s.cfg ∧ t.events = s.events ∧ t.received = s.received := by
  induction h with
  | done | wait => exact ⟨rfl, rfl, rfl⟩
  | act _ step _ ih => exact (action_frame step).trans ih

end TlsAuthentication.Bridge
