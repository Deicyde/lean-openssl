module

public import TlsAuthentication.Foundations.DrawCounters
public import TlsAuthentication.Foundations.DrawDemand
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Connect
import all HostComp
import all tls.Random

/-! # Comparing two verified replays during one API call -/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec Spec.TlsConn

@[expose] public def replies (t : Trace) : List Reply :=
  t.filterMap fun
    | .action (.draw s n) bs => some ((s,n),bs)
    | _ => none

public theorem replies_append (x y : Trace) :
    replies (x ++ y) = replies x ++ replies y := List.filterMap_append

public theorem replies_event (xs : List Reply) : replies (xs.map event) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

public inductive Chain (env : Env) (a : Answers) : Rng → Count → List Reply → Rng → Prop where
  | nil {g i} : Chain env a g i [] g
  | ask {g i s n bs mid j xs h}
      (out : (g.draw env s n).run.runFrom a i = (some (bs,mid),j))
      (more : Chain env a mid j xs h) : Chain env a g i (((s,n),bs)::xs) h

variable {g h k : Rng} {i j : Count} {env : Env} {a : Answers}
  {xs ys : List Reply} {u v : List Request}

public theorem replay_chain {t : Trace}
    (ok : (replayDraws env g t).runFrom a i = (some h,j)) : Chain env a g i (replies t) h := by
  induction t generalizing g i with
  | nil =>
    have e : g = h := Option.some.inj (Prod.mk.inj ok).1
    subst h; exact .nil
  | cons x t ih =>
    cases x with
    | incoming => exact ih ok
    | action op reply =>
      cases op <;> try exact ih ok
      rename_i s n
      rw [replayDraws,Connect.host_bind] at ok
      split at ok
      · rename_i bs mid out
        split at ok
        · rename_i same
          exact .ask (mid := mid) (j := ((g.draw env s n).run.runFrom a i).2)
            (Prod.ext (out.trans (by rw [same])) rfl) (ih ok)
        · cases ok
      · cases ok

public theorem chain_of_run {t : Trace}
    (ok : (replayDraws env g t).run a = some h) : Chain env a g (fun _ => 0) (replies t) h :=
  replay_chain (j := ((replayDraws env g t).runFrom a (fun _ => 0)).2) (Prod.ext ok rfl)

public theorem Small.left (b : Small (u ++ v)) : Small u := by
  obtain ⟨l,f⟩ := b
  rw [List.length_append] at l
  exact ⟨by omega,fun x h => f x (List.mem_append_left _ h)⟩

public theorem Small.right (b : Small (u ++ v)) : Small v := by
  obtain ⟨l,f⟩ := b
  rw [List.length_append] at l
  exact ⟨by omega,fun x h => f x (List.mem_append_right _ h)⟩

public theorem Chain.advance (c : Chain env a g i xs h) (b : Small (xs.map Prod.fst)) :
    Advance g h xs.length := by
  induction c with
  | nil => exact Advance.refl _
  | @ask g i s n bs mid j xs h out more ih =>
    obtain ⟨pos,lt⟩ := b.2 (s,n) (by simp)
    rw [List.length_cons,Nat.add_comm]
    exact (draw pos lt out).trans (ih (Small.right (u := [(s,n)]) b))

public theorem Chain.take (c : Chain env a g i (xs ++ ys) h) :
    ∃ k, Chain env a g i xs k := by
  induction xs generalizing g i with
  | nil => exact ⟨g,.nil⟩
  | cons x xs ih =>
    cases c with
    | ask out more =>
      obtain ⟨k,front⟩ := ih more
      exact ⟨k,.ask out front⟩

/-- Replay of a longer request list from exactly the same host indices
has the same replies on every common request. -/
public theorem Chain.cancel (c : Chain env a g i xs h) (d : Chain env a g i ys k)
    (same : ys.map Prod.fst = xs.map Prod.fst ++ u) :
    ∃ rest count, ys = xs ++ rest ∧ rest.map Prod.fst = u ∧ Chain env a h count rest k := by
  induction c generalizing ys with
  | nil => exact ⟨ys,_,rfl,same,d⟩
  | @ask g i s n bs mid j xs h out more ih =>
    cases d with
    | nil => cases same
    | @ask _ _ s' n' bs' mid' j' ys _ out' more' =>
      obtain ⟨pair,eq⟩ := List.cons.inj same
      change (s',n') = (s,n) at pair
      cases pair
      rw [out] at out'
      cases out'
      obtain ⟨rest,count,rfl,e,tail⟩ := ih more' eq
      exact ⟨rest,count,rfl,e,tail⟩

public theorem Chain.agree (c : Chain env a g i xs h) (d : Chain env a g i ys k)
    (same : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  obtain ⟨rest,_,e,empty,_⟩ := c.cancel d (u := []) (by simpa using same.symm)
  have : rest = [] := List.map_eq_nil_iff.mp empty
  simp [e,this]

private theorem no_extra (c : Chain env a g i xs h) (d : Chain env a g i ys h)
    (same : ys.map Prod.fst = xs.map Prod.fst ++ u) (b : Small (ys.map Prod.fst)) :
    xs = ys := by
  obtain ⟨rest,_,e,eq,tail⟩ := c.cancel d same
  rw [e,List.map_append] at b
  have adv := tail.advance b.right
  have limit := b.right.1
  rw [List.length_map] at limit
  have := List.length_eq_zero_iff.mp (adv.no_return limit)
  simp [e,this]

/-- Equal starting and ending states force the *boundary* to agree whenever
both chunks request prefixes of one short list of draws. -/
public theorem Chain.boundary (c : Chain env a g i xs h) (d : Chain env a g i ys h)
    (same : xs.map Prod.fst ++ u = ys.map Prod.fst ++ v)
    (b : Small (xs.map Prod.fst ++ u)) : xs = ys := by
  rcases List.append_eq_append_iff.mp same with ⟨_,e,_⟩ | ⟨_,e,_⟩
  · rw [same] at b
    exact no_extra c d e b.left
  · exact (no_extra d c e b.left).symm

end TlsAuthentication.Targets.Recorder.Progress
