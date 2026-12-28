module

public import TlsAuthentication.Foundations.DrawScript
import all TlsAuthentication.Foundations.TrackContinue
import all TlsAuthentication.Foundations.AnnotateConnect
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Foundations.ShapeDrain
import all TlsAuthentication.FlightPath
import all TlsAuthentication.Resume
import all tls.Client
import all tls.Messages.ClientHello
import all tls.ClientComp
import all tls.Connection
import all tls.Connection.State
import all tls.Connection.Driver
import all Partial
import all HostComp

/-! # A live connect cannot return to the start of the handshake -/

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn

variable {ans : Answers} {n m : Count} {env : Env} {s t : State}
  {addr : Vector UInt8 4} {reply : Result} {cfg : Config}

private theorem head_program (cfg : Config) :
    ∃ f, handshake cfg = .action (.draw .publicDrbg 32) f := ⟨_,rfl⟩

private theorem at_start {raw out : Bytes} (h : Tracked cfg s [] raw out) :
    s.stage = .start := by
  have phase := h.phase
  unfold Phase at phase
  obtain ⟨f,head⟩ := head_program cfg
  cases stage : s.stage <;> rw [stage] at phase
  · rw [head] at phase
    cases phase.1
  · rw [head] at phase
    cases phase.1
  · exact False.elim phase

private theorem cannot_return (pre : Possible Tracked s) (start : s.stage = .start)
    (h : At ans n continueHandshake env s () t m) : t.stage ≠ .start := by
  obtain ⟨c,prev,raw,out,tracked⟩ := pre
  unfold continueHandshake at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [State.inMessage,tracked.outside,Bool.false_eq_true,↓reduceIte] at h
  unfold receiveHandshake at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [start,↓reduceIte] at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  obtain ⟨_,mid,_,ran,rest⟩ := at_bind h
  have current := (initial start ran).next ⟨c,prev,raw,out,tracked⟩
  obtain ⟨_,seg⟩ := Bridge.resume_segment (at_ok ran)
  have progressed : mid.stage ≠ .start := by
    rcases Bridge.Segment.destination seg with ⟨_,e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> intro bad <;> cases bad
  obtain ⟨_,_,_,read,proceed⟩ := at_bind rest
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  split at proceed
  case' h_2 =>
    simp only [Bool.false_eq_true,↓reduceIte] at proceed
    obtain ⟨_,rfl,rfl⟩ := at_pure proceed
    exact progressed
  rename_i receiver waiting
  simp only [↓reduceIte] at proceed
  obtain ⟨_,_,_,read,proceed⟩ := at_bind proceed
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  split at proceed
  · rename_i closed
    obtain ⟨_,frame,_⟩ := drop_input (at_ok proceed) closed
    rw [frame.stage]
    exact progressed
  obtain ⟨_,after,_,loop,proceed⟩ := at_bind proceed
  obtain ⟨_,_,_,_,_,_,_,_,advance⟩ := read_loop drain_effect current loop
  obtain ⟨cc,xs,in0,out0,before⟩ := current
  have remains : after.stage ≠ .start := by
    intro bad
    have ph := (advance cc xs in0 out0 before).phase
    simp only [Phase,bad] at ph
    have empty : xs = [] := (List.append_eq_nil_iff.mp ph.1).1
    subst xs
    exact progressed (at_start before)
  obtain ⟨_,_,_,read,finish⟩ := at_bind proceed
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  split at finish <;> split at finish
  all_goals
    first
    | obtain ⟨_,rfl,rfl⟩ := at_pure (env := env) finish; exact remains
    | obtain ⟨rfl,rfl⟩ := at_modify (env := env) finish; exact remains

private theorem from_start {x : Option Result} (start : s.stage = .start)
    (h : StepAt ans n connect.run env s x t m) (live : t.stage ≠ .failed) :
    At ans n continueHandshake env {s with status.wantRead := false} () t m := by
  unfold connect at h
  have h := call_at_get h
  simp only [State.handshakeDone,start,Bool.false_and,Bool.false_eq_true,↓reduceIte] at h
  rcases call_at_cases h with stop | ⟨_,_,_,clear,h⟩
  · cases stop
  cases clear
  rcases call_at_cases h with stop | ⟨_,_,_,completed,h⟩
  · exact complete_live stop live
  cases h
  exact complete_live completed live

public theorem connect_leaves_start {raw out : Bytes}
    (pre : Tracked cfg (core s) [] raw out)
    (run : (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply))
    (live : t.stage ≠ .failed) : t.stage ≠ .start := by
  have start : s.stage = .start := at_start (s := core s) pre
  let final := ((Spec.TlsConn.step addr s .connect).run.runFrom ans (fun _ => 0)).2
  have exactRun : (Spec.TlsConn.step addr s .connect).run.runFrom ans (fun _ => 0) =
      (.done (t,reply),final) := Prod.ext run rfl
  unfold Spec.TlsConn.step at exactRun
  obtain ⟨_,_,clock,h⟩ := split_at exactRun
  cases clock
  obtain ⟨⟨_,_⟩,_,body,h⟩ := split_at h
  cases h
  change StepAt _ _ (execute .connect) _ s _ t _ at body
  unfold execute runCall at body
  obtain ⟨_,_,_,read,body⟩ := op_at_bind body
  cases read
  obtain ⟨_,_,_,set,body⟩ := op_at_bind body
  cases set
  simp only [start,Bool.false_eq_true,↓reduceIte] at body
  obtain ⟨_,_,_,ran,body⟩ := op_at_bind body
  cases body
  have step := from_start (start := by rfl) ran live
  refine cannot_return ?_ (by rfl) step
  refine ⟨cfg,[],raw,out,pre.config,pre.outside,pre.written,?_⟩
  have ph := pre.phase
  simp only [Phase,show (core s).stage = .start from start] at ph
  exact ⟨rfl,ph.2⟩

end TlsAuthentication.Targets.Recorder
