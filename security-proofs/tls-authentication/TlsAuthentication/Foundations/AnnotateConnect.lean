module

public import TlsAuthentication.Foundations.AnnotateClock
public import TlsAuthentication.Foundations.AnnotateEffects
import all TlsAuthentication.Foundations.AnnotateActions
import all TlsAuthentication.Api
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all Partial
import all HostComp

/-! # The exact host counters on a live API connect -/

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn

variable {α β : Type} {ans : Answers} {n m : Count} {env : Env} {s t : State}

private def StepAt (ans : Answers) (n : Count) (p : Op α) (env : Env)
    (s : State) (x : α) (t : State) (m : Count) : Prop :=
  ((p.run env).run s).run.runFrom ans n = (.done (x,t),m)

private theorem op_at_bind {p : Op α} {f : α → Op β} {y : β}
    (h : StepAt ans n (p >>= f) env s y t m) :
    ∃ x mid i, StepAt ans n p env s x mid i ∧ StepAt ans i (f x) env mid y t m :=
  op_split h

private theorem call_at_cases {p : CallOp α} {f : α → CallOp β} {y : Option β}
    (h : StepAt ans n (p >>= f).run env s y t m) :
    StepAt ans n p.run env s none t m ∨
      ∃ x mid i, StepAt ans n p.run env s (some x) mid i ∧
        StepAt ans i (f x).run env mid y t m := by
  change StepAt ans n (p.run >>= fun z => match z with
    | some x => (f x).run
    | none => pure none) env s y t m at h
  obtain ⟨x,mid,i,hp,hf⟩ := op_at_bind h
  cases x with
  | none => cases hf; exact .inl hp
  | some x => exact .inr ⟨x,mid,i,hp,hf⟩

private theorem call_at_get {f : State → CallOp α} {x : Option α}
    (h : StepAt ans n ((get : CallOp State) >>= f).run env s x t m) :
    StepAt ans n (f s).run env s x t m := by
  rcases call_at_cases h with stop | ⟨first,mid,i,read,rest⟩
  · cases stop
  · cases read; exact rest

private theorem attempt_live {x : Option Unit}
    (h : StepAt ans n (attempt continueHandshake).run env s x t m)
    (live : t.stage ≠ .failed) :
    At ans n continueHandshake env s () t m := by
  unfold attempt at h
  obtain ⟨res,mid,i,step,h⟩ := op_at_bind h
  cases res with
  | error reason =>
    obtain ⟨_,last,_,fail,stop⟩ := op_at_bind h
    cases stop
    exact (live (Bridge.failed ⟨ans, i, congrArg Prod.fst fail⟩)).elim
  | ok result =>
    cases result
    cases h
    exact step

private theorem complete_live {x : Option Unit}
    (h : StepAt ans n completeHandshake.run env s x t m)
    (live : t.stage ≠ .failed) :
    At ans n continueHandshake env s () t m := by
  unfold completeHandshake at h
  rcases call_at_cases h with stop | ⟨_,mid,_,resumed,h⟩
  · exact attempt_live stop live
  have h := call_at_get h
  unfold guard at h
  split at h <;> cases h <;> exact attempt_live resumed live

private theorem connect_live {x : Option Result}
    (h : StepAt ans n connect.run env s x t m)
    (live : t.stage ≠ .failed) :
    (t = s ∧ n = m) ∨ At ans n continueHandshake env {s with status.wantRead := false} () t m := by
  unfold connect at h
  have h := call_at_get h
  dsimp only at h
  split at h
  · cases h; exact .inl ⟨rfl,rfl⟩
  right
  rcases call_at_cases h with stop | ⟨_,mid,_,clear,h⟩
  · cases stop
  cases clear
  rcases call_at_cases h with stop | ⟨_,_,_,completed,h⟩
  · exact complete_live stop live
  cases h
  exact complete_live completed live

private theorem execute_live {r : Result}
    (h : StepAt ans n (execute .connect) env s r t m)
    (alive : s.stage ≠ .failed) (live : t.stage ≠ .failed) :
    (∃ status, t = {s with status := status} ∧ n = m) ∨
    ∃ status, At ans n continueHandshake env {s with status := status} () t m := by
  unfold execute runCall at h
  obtain ⟨first,mid,i,read,h⟩ := op_at_bind h
  cases read
  obtain ⟨_,started,j,set,h⟩ := op_at_bind h
  cases set
  split at h
  · rename_i failed
    cases stage : s.stage <;> simp [stage] at failed
    exact (alive stage).elim
  · obtain ⟨_,_,_,body,h⟩ := op_at_bind h
    cases h
    rcases connect_live body live with eq | ran
    · exact .inl ⟨_,eq⟩
    · exact .inr ⟨_,ran⟩

/-- Host counters just after the mandatory time query. -/
@[expose] public def beginCounts : Count := fun o => if o = .clock then 1 else 0

public theorem live_connect_counted {addr : Vector UInt8 4} {reply : Result}
    (run : (Spec.TlsConn.step addr s .connect).run.runFrom ans (fun _ => 0) =
      (.done (t,reply),m))
    (alive : s.stage ≠ .failed) (live : t.stage ≠ .failed) :
    (∃ status, t = {s with status := status} ∧ beginCounts = m) ∨
    ∃ status, At ans beginCounts continueHandshake ⟨addr, ans .clock 0 / 10^9⟩
      {s with status := status} () t m := by
  unfold Spec.TlsConn.step at run
  obtain ⟨time,idx,clock,h⟩ := split_at run
  cases clock
  obtain ⟨⟨result,last⟩,j,body,h⟩ := split_at h
  cases h
  exact execute_live body alive live

/-- The live API call either changed only status or ran the actual
handshake continuation after one clock read and no host random bytes. -/
public theorem live_connect {addr : Vector UInt8 4} {reply : Result}
    (run : (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply))
    (alive : s.stage ≠ .failed) (live : t.stage ≠ .failed) :
    (∃ status, t = {s with status := status}) ∨
    ∃ (a b : State) (m n : Count), (∃ status, a = {s with status := status}) ∧
      (∃ status, t = {b with status := status}) ∧ n .randomByte = 0 ∧
      At ans n continueHandshake ⟨addr, ans .clock 0 / 10^9⟩ a () b m := by
  let initial : Count := fun _ => 0
  let final := ((Spec.TlsConn.step addr s .connect).run.runFrom ans initial).2
  have exactRun : (Spec.TlsConn.step addr s .connect).run.runFrom ans initial =
      (.done (t,reply),final) := Prod.ext run rfl
  rcases live_connect_counted exactRun alive live with ⟨status,eq,_⟩ | ⟨status,ran⟩
  · exact .inl ⟨status,eq⟩
  · exact .inr ⟨_,_,_,_,⟨status,rfl⟩,⟨_,rfl⟩,rfl,ran⟩

end TlsAuthentication.Targets.Recorder
