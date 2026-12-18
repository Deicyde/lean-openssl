module
public import TlsAuthentication.Witness.DriverMessage
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.ClientRun
import all TlsAuthentication.Witness.Grid
import all TlsAuthentication.Witness.SetupMeter
import all Spec
import all TlsAuthentication.Foundations.Framing
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Keys
import all tls.Records.Input
import all tls.Records.Output
import all tls.ClientComp
import all tls.Client
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Random
import all HostComp
import all Partial
import Init.Data.Range.Lemmas

/-! # From actual driver transitions to the two connect results -/
namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

variable {s t : Client}

private theorem call_bind {α β : Type} {p : CallOp α} {f : α → CallOp β}
    {a : α} {b : Option β} {m : Client}
    (h : (p.run env).run s = pure (some a,m)) (j : ((f a).run env).run m = pure (b,t)) :
    ((p >>= f : CallOp β).run env).run s = pure (b,t) := by
  change ((p.run env).run s >>= fun (x,i) =>
    ((match x with | some x => (f x).run | none => (pure none : Op (Option β))) env).run i) = _
  rw [h]
  exact j

private theorem call_stop {α β : Type} {p : CallOp α} {f : α → CallOp β}
    (h : (p.run env).run s = pure (none,t)) :
    ((p >>= f : CallOp β).run env).run s = pure (none,t) := by
  change ((p.run env).run s >>= fun (x,i) =>
    ((match x with | some x => (f x).run | none => (pure none : Op (Option β))) env).run i) = _
  rw [h]
  rfl

private theorem attempt_ok {p : AlertOp Unit} (h : Effect p s () t) :
    ((attempt p).run env).run s = pure (some (),t) := by
  unfold attempt OptionT.run
  apply op_step (p := p.run) (a := (Except.ok () : Except Failure Unit)) (m := t)
  · exact h
  · rfl

private theorem complete (h : Effect continueHandshake s () t) :
    (completeHandshake.run env).run s =
      pure ((if t.handshakeDone then some () else none),t) := by
  unfold completeHandshake
  refine call_bind (attempt_ok h) ?_
  refine call_bind (m := t) (a := t) (by rfl) ?_
  unfold guard
  split <;> rfl

private theorem body (initial : s.handshakeDone = false)
    (h : Effect continueHandshake {s with status.wantRead := false} () t) :
    (connect.run env).run s =
      pure ((if t.handshakeDone then some (.ret 1) else none),t) := by
  unfold connect
  refine call_bind (m := s) (a := s) (by rfl) ?_
  simp only [initial,Bool.false_eq_true, ↓reduceIte]
  refine call_bind (a := ()) (m := {s with status.wantRead := false}) (by rfl) ?_
  have done := complete h
  cases ht : t.handshakeDone <;> rw [ht] at done
  · apply call_stop
    exact done
  · refine call_bind (m := t) (a := ()) ?_ (by rfl)
    exact done

private theorem execute_call (start : s.stage = .start ∨ ∃ r, s.stage = .handshake r)
    (h : Effect continueHandshake {s with status := {}} () t) :
    ((execute .connect) env).run s =
      pure ((if t.handshakeDone then .ret 1 else .ret (-1)),t) := by
  rw [execute,runCall]
  refine op_step (a := s) (m := s) (by rfl) ?_
  have init : s.handshakeDone = false := by
    rcases start with hs | ⟨r,hs⟩ <;> simp [Spec.TlsConn.State.handshakeDone, hs]
  dsimp only
  rcases start with stg|⟨_,stg⟩ <;> simp only [stg,Bool.false_eq_true,↓reduceIte]
  all_goals
    let st := {s with status.error := false}
    refine op_step (a := ()) (m := st) (by rfl) ?_
    refine op_step (a := (if t.handshakeDone then some (Result.ret 1) else none)) (m := t) ?_ ?_
    · exact body (s := st) init h
    · cases t.handshakeDone <;> rfl

public theorem connect_result (ω : Tape) (part : Nat)
    (start : s.stage = .start ∨ ∃ r, s.stage = .handshake r)
    (h : Effect continueHandshake {s with status := {}} () t) :
    Handshake.connectAt ω part s =
      (.done (t,if t.handshakeDone then .ret 1 else .ret (-1)),0) := by
  have run := execute_call start h
  let ans := gridHost epoch ω.2 part
  let cnt : Spec.HostOp → Nat := fun op => if op = .clock then (0 : Nat) + 1 else 0
  have now : HostComp.now.runFrom ans (fun _ => 0) = (epoch,cnt) := by
    change (gridHost epoch ω.2 part .clock 0 / 10^9,cnt) = _
    rw [grid_clock]
  let f : Nat → PartialComp (Client × Result) := fun time => do
    let (x,i) ← ((execute .connect).run ⟨address,time⟩).run s
    return (i,x)
  have out : ((liftM HostComp.now : PartialComp Nat) >>= f).run.runFrom ans (fun _ => 0) =
      (.done (t, if t.handshakeDone then Result.ret 1 else .ret (-1)),cnt) := by
    rw [HostUse.bind_done _ (HostUse.lift_done now)]
    dsimp only [f,ReaderT.run]
    unfold env at run
    rw [run]
    rfl
  change Handshake.counted ((liftM HostComp.now : PartialComp Nat) >>= f).run ans = _
  unfold Handshake.counted
  rw [out]
  rfl

end TlsAuthentication.Witness.Site.Driver
