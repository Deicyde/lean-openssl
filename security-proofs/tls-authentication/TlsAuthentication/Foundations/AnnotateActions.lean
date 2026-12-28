module

public import TlsAuthentication.Foundations.AnnotateAt
import all TlsAuthentication.Resume
import all TlsAuthentication.Targets.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Random
import all tls.Wire
import all TlsAuthentication.Connect
import all TlsAuthentication.Bridge
import all tls.Connection.State
import all tls.Connection.Driver
import all Partial
import all HostComp

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn Spec.Tlsext

variable {α : Type} {ans : Answers} {n m i : Count} {env : Env} {s t : State} {g g' : Rng}
  {p : ClientComp Unit} {xs ys : Trace} {u : Unit}

attribute [local irreducible] Rng.draw

/-- Drawing in successive parts of one connect preserves every counter. -/
public theorem replay_append_at {g'' : Rng}
    (front : (replayDraws env g xs).runFrom ans n = (some g',i))
    (tail : (replayDraws env g' ys).runFrom ans i = (some g'',m)) :
    (replayDraws env g (xs ++ ys)).runFrom ans n = (some g'',m) := by
  induction xs generalizing g n with
  | nil =>
    cases front
    exact tail
  | cons x xs ih =>
    rw [List.cons_append]
    cases x with
    | incoming => exact ih front
    | action op answer =>
      cases op <;> try exact ih front
      rw [replayDraws,Connect.host_bind] at front ⊢
      split at front
      · rename_i a b eq
        split at front
        · rename_i same
          rw [ite_eq_left same]
          exact ih front
        · cases front
      · cases front

private theorem append_rng {msg : Bytes}
    (h : appendRecord ContentType.handshake none s msg = some t) : t.rng = s.rng := by
  unfold appendRecord at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rfl
    · cases h
  · cases h
    rfl

private theorem flight_rng {messages : List Bytes}
    (h : messages.foldlM (appendRecord ContentType.handshake none) s = some t) :
    t.rng = s.rng := by
  induction messages generalizing s with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp h
    exact (ih rest).trans (append_rng first)

private theorem draw_lift {p : HostComp α} {a : α}
    (h : At ans n (liftM p) env s a t m) :
    s = t ∧ p.runFrom ans n = (a,m) := by
  change ((((liftM p : PartialComp α) >>= fun y => pure (y,s)) >>= fun (v,z) =>
    (pure ((Except.ok v : Except Failure α), z) : PartialComp _)).run.runFrom ans n) =
      (.done (.ok a,t),m) at h
  obtain ⟨⟨v,z⟩, j, hp, ht⟩ := split_at h
  cases ht
  obtain ⟨r,k,hl,hr⟩ := split_at hp
  cases hr
  change (p >>= fun y => HostComp.pure (Partial.done y)).runFrom ans n = _ at hl
  rw [Connect.host_bind] at hl
  cases eq : p.runFrom ans n with
  | mk value idx =>
    rw [eq] at hl
    cases hl
    exact ⟨rfl,rfl⟩

private theorem act_draw {src : RandomSource} {k : Nat} {bs : Bytes}
    (h : At ans n (Bridge.action (.draw src k)) env s bs t m) :
    (s.rng.draw env src k).run.runFrom ans n = (some (bs,t.rng),m) := by
  unfold Bridge.action runAction at h
  obtain ⟨_, _, _, read, h⟩ := at_bind h
  cases read
  obtain ⟨_, _, _, read, h⟩ := at_bind h
  cases read
  obtain ⟨reply, _, _, drawn, h⟩ := at_bind h
  obtain ⟨rfl, draw⟩ := draw_lift drawn
  split at h
  · obtain ⟨_, _, _, update, ret⟩ := at_bind h
    cases update
    cases ret
    exact draw
  · exact (Bridge.alert_throw (at_ok h)).elim

private theorem act_send {messages : List Bytes}
    (h : At ans n (Bridge.action (.send messages)) env s u t m) :
    t.rng = s.rng ∧ n = m := by
  unfold Bridge.action runAction writeHandshakeFlight at h
  obtain ⟨_, _, _, read, res⟩ := at_bind h
  cases read
  dsimp only at res
  split at res
  · rename_i next eq
    cases res
    exact ⟨flight_rng eq,rfl⟩
  · exact (Bridge.alert_throw (at_ok res)).elim

private theorem act_ccs
    (h : At ans n (Bridge.action .sendChangeCipherSpec) env s u t m) :
    t.rng = s.rng ∧ n = m := by
  unfold Bridge.action runAction writeChangeCipherSpec at h
  obtain ⟨_, _, _, read, res⟩ := at_bind h
  cases read
  dsimp only at res
  split at res <;> cases res <;> exact ⟨rfl,rfl⟩

private theorem act_update {requested : Bool}
    (h : At ans n (Bridge.action (.updateReadKeys requested)) env s u t m) :
    t.rng = s.rng ∧ n = m := by
  unfold Bridge.action runAction updateReadKeys at h
  obtain ⟨_, _, _, read, res⟩ := at_bind h
  cases read
  dsimp only at res
  split at res
  · cases res; exact ⟨rfl,rfl⟩
  · exact (Bridge.alert_throw (at_ok res)).elim

private theorem at_action {op : ClientAction} {reply : op.Result}
    (h : At ans n (Bridge.action op) env s reply t m) :
    (∀ k, Step.action .now k ∈ [Step.action op reply] → k = env.now) ∧
    (replayDraws env s.rng [Step.action op reply]).runFrom ans n = (some t.rng,m) := by
  cases op with
  | draw src k =>
    refine ⟨by simp, ?_⟩
    rw [replayDraws, Connect.host_bind, act_draw h]
    simp only [ite_true, replayDraws]
    rfl
  | now =>
    cases h
    exact ⟨by simp, rfl⟩
  | setReadKeys | setWriteKeys =>
    cases h
    exact ⟨by simp, rfl⟩
  | send =>
    obtain ⟨same, rfl⟩ := act_send h
    rw [same]
    exact ⟨by simp, rfl⟩
  | sendChangeCipherSpec =>
    obtain ⟨same, rfl⟩ := act_ccs h
    rw [same]
    exact ⟨by simp, rfl⟩
  | updateReadKeys =>
    obtain ⟨same, rfl⟩ := act_update h
    rw [same]
    exact ⟨by simp, rfl⟩

private theorem until_at (h : At ans n (runUntilReceive p) env s u t m) :
    ∃ xs, Bridge.Segment env p s xs t ∧
      (∀ k, Step.action .now k ∈ xs → k = env.now) ∧
      (replayDraws env s.rng xs).runFrom ans n = (some t.rng,m) := by
  induction p generalizing s n with
  | pure x =>
    cases x
    rw [runUntilReceive] at h
    cases h
    exact ⟨[],.done,by simp,rfl⟩
  | awaitMessage types next _ =>
    rw [runUntilReceive] at h
    cases h
    exact ⟨[],.wait,by simp,rfl⟩
  | action op next ih =>
    rw [runUntilReceive] at h
    obtain ⟨r,mid,j,step,rest⟩ := at_bind h
    obtain ⟨xs,segment,clocks,tail⟩ := ih r rest
    obtain ⟨clock,front⟩ := at_action (op := op) step
    refine ⟨_,.act r (at_ok step) segment,?_,replay_append_at front tail⟩
    intro k mem
    rcases List.mem_cons.mp mem with first | after
    · exact clock k (List.mem_singleton.mpr first)
    · exact clocks k after
  | abort =>
    rw [runUntilReceive] at h
    exact (Bridge.alert_throw (at_ok h)).elim
  | loops =>
    rw [runUntilReceive] at h
    cases h

private theorem op_split {β : Type} {a : Op α} {f : α → Op β} {y : β}
    (h : (((a >>= f).run env).run s).run.runFrom ans n = (.done (y,t),m)) :
    ∃ x mid j, ((a.run env).run s).run.runFrom ans n = (.done (x,mid),j) ∧
      (((f x).run env).run mid).run.runFrom ans j = (.done (y,t),m) := by
  change (((a.run env).run s >>= fun (x,mid) => ((f x).run env).run mid).run.runFrom ans n) = _ at h
  obtain ⟨⟨x,mid⟩, j, hp, hf⟩ := split_at h
  exact ⟨x,mid,j,hp,hf⟩

private theorem try_at {body : AlertOp Unit} {handler : Failure → AlertOp Unit}
    (h : At ans n (tryCatch body handler) env s u t m)
    (onError : ∀ e mid, Bridge.Ok (handler e) env mid u t → False) :
    At ans n body env s u t m := by
  change (((ExceptT.tryCatch body handler).run.run env).run s).run.runFrom ans n =
    (.done (.ok u,t),m) at h
  unfold ExceptT.tryCatch ExceptT.run at h
  obtain ⟨result,mid,j,hp,hf⟩ := op_split h
  cases result with
  | ok x =>
    cases hf
    exact hp
  | error e => exact (onError e mid (at_ok (ans := ans) (n := j) (m := m) hf)).elim

/-- The recorded segment is the original execution with this call's own
answers, draw positions and clock. There are no synthetic host actions. -/
public theorem resume_at (h : At ans n (resume p) env s u t m) :
    ∃ xs, Bridge.Segment env p s xs t ∧
      (∀ k, Step.action .now k ∈ xs → k = env.now) ∧
      (replayDraws env s.rng xs).runFrom ans n = (some t.rng,m) := by
  unfold resume at h
  obtain ⟨_,_,_,read,res⟩ := at_bind h
  cases read
  apply until_at (u := u)
  refine try_at res ?_
  intro e mid failed
  obtain ⟨_, _, _, bad⟩ := Bridge.alert_bind failed
  exact Bridge.alert_throw bad

end TlsAuthentication.Targets.Recorder
