module

public import TlsAuthentication.Foundations.DrawChain
import all TlsAuthentication.Targets.Client
import all tls.Connection.State
import all Spec

/-!
# Agreement at an incoming message

The logged calls can have different trace lengths. Count incoming
events to locate the call containing a designated server message.
Compare complete earlier calls using both end states. In the last
call only the common prefix of requests is needed.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec.TlsConn

@[expose] public def mark (t : Trace) := (incomingEvents t).length

public theorem mark_append (t u : Trace) : mark (t ++ u) = mark t + mark u := by
  unfold mark incomingEvents
  rw [List.filterMap_append,List.length_append]

public theorem mark_event (xs : List Reply) : mark (xs.map event) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem locate {x y pre post : Trace} {msg : Incoming}
    (cut : x ++ y = pre ++ .incoming msg :: post) :
    (∃ u, pre = x ++ u ∧ y = u ++ .incoming msg :: post ∧ mark x ≤ mark pre) ∨
    (∃ u, x = pre ++ u ∧ mark pre < mark x) := by
  rcases List.append_eq_append_iff.mp cut with ⟨u,e,r⟩ | ⟨u,e,r⟩
  · exact .inl ⟨u,e,r,by rw [e,mark_append]; omega⟩
  · cases u with
    | nil =>
      rw [List.append_nil] at e
      subst x
      exact .inl ⟨[],by simp,r.symm,by omega⟩
    | cons z zs =>
      have head := (List.cons.inj r).1
      subst z
      refine .inr ⟨_,e,?_⟩
      rw [e,mark_append]
      change mark pre < mark pre + ((incomingEvents zs).length + 1)
      omega

variable {addr : Vector UInt8 4} {host : Spec.Host} {i : Nat} {s last last' : State}
  {r r' : Recorder} {log : List (Call × Result)} {t t' pre pre' post post' : Trace}
  {m m' : Incoming}

/-- Both traces reach the same incoming message index with the same short
sequence of requests. Their replies on the way to that cut coincide. -/
public theorem logged_prefix (left : Logged r addr host i s log last t)
    (right : Logged r' addr host i s log last' t')
    (cut : t = pre ++ .incoming m :: post) (cut' : t' = pre' ++ .incoming m' :: post')
    (index : mark pre = mark pre')
    (same : (replies pre).map Prod.fst = (replies pre').map Prod.fst)
    (short : Small ((replies pre).map Prod.fst)) : replies pre = replies pre' := by
  induction left generalizing pre pre' t' with
  | nil => simp at cut
  | @cons i s q ans mid chunk tail last rest orig _ events _ random _ more ih =>
    cases right with
    | @cons _ _ _ _ mid' chunk' _ _ rest' orig' _ events' _ random' _ more' =>
      rw [orig] at orig'
      cases orig'
      have ix : mark chunk = mark chunk' :=
        congrArg List.length (List.append_cancel_left (events.symm.trans events'))
      have a := chain_of_run random
      have b := chain_of_run random'
      rcases locate cut with ⟨u,e,f,le⟩ | ⟨u,e,lt⟩ <;>
        rcases locate cut' with ⟨v,e',f',le'⟩ | ⟨v,e',lt'⟩
      · rw [e,e',mark_append,mark_append] at index
        rw [e,e',replies_append,replies_append,List.map_append,List.map_append] at same
        rw [e,replies_append,List.map_append] at short
        have split := a.boundary b same short
        rw [split] at same
        have tailEq := ih more' f f' (by omega) (List.append_cancel_left same) short.right
        rw [e,e',replies_append,replies_append,split,tailEq]
      · omega
      · omega
      · rw [e,replies_append] at a
        rw [e',replies_append] at b
        obtain ⟨_,front⟩ := a.take
        obtain ⟨_,front'⟩ := b.take
        exact front.agree front' same

end TlsAuthentication.Targets.Recorder.Progress
