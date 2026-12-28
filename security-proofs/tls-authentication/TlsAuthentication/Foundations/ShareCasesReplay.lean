module

public import TlsAuthentication.Foundations.ShareCasesBound
public import TlsAuthentication.Foundations.DrawScript
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all tls.ClientComp

/-!
# Exchange failure on a trace with ideal replies

Replay follows the public draw order, including calls without any draws.
The request list may depend on the sample. The bound below covers every
possible byte offset so that no independence of those requests is needed.
-/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Composition Spec.TlsConn Spec.Tlsext Channel Generator

attribute [local irreducible] exchange

variable {Ω Ξ S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {law : Law Ξ} {project : Ξ → Ω} {tape : Ξ → Bytes} {size : Nat}
  {l : Limits} {fail dist : Rat} {t : Trace} {bs : Bytes}

@[expose] public def replay (tape : Bytes) : List Receipt → List Receipt
  | [] => []
  | x :: xs => { x with answer := tape.take x.count } :: replay (tape.drop x.count) xs

/-- The ideal transcript has exactly the replies exposed by the game,
with the same success markers and public request boundaries. -/
public theorem replay_responses (tape : Bytes) (xs : List Receipt) :
    responses false tape (replay tape xs) = responses true tape xs := by
  induction xs generalizing tape with
  | nil => rfl
  | cons x xs ih =>
    rw [replay, responses, responses, ih]
    rfl

@[expose] public def payload (t : Trace) : Bytes :=
  t.flatMap fun
    | .action (.draw _ _) reply => reply
    | _ => []

public theorem replay_payload (tape : Bytes) (xs : List Receipt) :
    payload ((replay tape xs).map Receipt.event) = tape.take (volume xs) := by
  induction xs generalizing tape with
  | nil => rfl
  | cons x xs ih =>
    rw [replay, List.map_cons]
    change tape.take x.count ++ payload ((replay (tape.drop x.count) xs).map Receipt.event) =
      tape.take (x.count + volume xs)
    rw [ih, List.take_add]

public theorem share_payload {group : NamedGroup} {input : Bytes} (h : ShareDraws t group input) :
    ∃ a b : Bytes, payload (events t) = a ++ input ++ b := by
  obtain ⟨pre,post,draw⟩ := h
  refine ⟨payload (events pre),payload (events post),?_⟩
  rcases draw with ⟨_,rfl⟩ | ⟨_,seed,scalar,_,_,rfl,rfl⟩
  · rw [events_append, events_append, payload, List.flatMap_append, List.flatMap_append]
    simp [events,payload]
  · rw [events_append, events_append, payload, List.flatMap_append, List.flatMap_append]
    simp [events,payload,List.append_assoc]

public theorem replay_front {xs : List Receipt}
    (aligned : events t = (replay bs xs).map Receipt.event) :
    payload (events t) <+: bs := by
  rw [aligned, replay_payload]
  exact List.take_prefix _ _

/-- Every recorded share, including a two-draw hybrid share, is a contiguous
window of the ideal generator input. -/
public theorem share_window {group : NamedGroup} {input : Bytes}
    (front : payload (events t) <+: bs) (h : ShareDraws t group input) :
    ∃ off, off + input.length ≤ bs.length ∧ (bs.drop off).take input.length = input := by
  obtain ⟨a,b,left⟩ := share_payload h
  obtain ⟨rest,rfl⟩ := front
  refine ⟨a.length,?_,?_⟩
  · rw [left]; simp only [List.length_append]; omega
  · rw [left,List.append_assoc,List.append_assoc,List.drop_left,List.take_left]

@[expose] public def ReplayFailure (d : Deployment Ω S) (plan : ServicePlan S)
    (project : Ξ → Ω) (tape : Ξ → Bytes) (x : Ξ) : Prop :=
  ∃ i, i < plan.slots ∧ ∃ t : Trace, payload (events t) <+: tape x ∧
    ExchangeFailed t (d.server.ephemeral (d.initial (project x)) i)

public theorem replay_cover {x : Ξ} (len : (tape x).length = size)
    (bad : ReplayFailure d plan project tape x) :
    AnyFailure d plan project tape size size (fun j _ => j) x := by
  obtain ⟨i,lt,t,pre,_,g,hg,input,h,width,_,failed⟩ := bad
  obtain ⟨off,fit,window⟩ := share_window pre h
  rw [len,width] at fit
  rw [width] at window
  have pos : 0 < clientWidth g := by unfold clientWidth; split <;> decide
  refine ⟨i,lt,off,by omega,g,hg,fit,?_⟩
  rw [window]
  exact failed

public theorem replay_bound (joint : Generator.Product d.law law project tape size)
    (coins : IndependentCoins d plan en) (game : ExtractedKey l fail dist) (nn : 0 ≤ fail) :
    law.probability (ReplayFailure d plan project tape) ≤
      (plan.slots : Rat) * ((size : Rat) * (fail + fail)) :=
  Rat.le_trans (event_le law (fun x hx => replay_cover (joint.1.1 x hx)))
    (any_bound joint coins game nn size (fun j _ => j))

end TlsAuthentication.Foundations.Origins.ShareCases
