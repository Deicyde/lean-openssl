module

public import TlsAuthentication.Foundations.DrawBoundary
import all TlsAuthentication.Foundations.DrawBoundary
import all TlsAuthentication.Targets.Client
import all tls.Connection.State
import all tls.Random
import all Spec
import all HostComp

/-!
# Executable reconstruction of draw replies before an incoming message

Execute the original calls in order. Their event-count increments locate
the call containing the selected incoming message. For earlier calls,
replay the requests until the post-call generator state is reached.
A short nonempty successful chain cannot reach its starting state, so
this stopping rule leaves exactly the requests for subsequent calls.
In the selected call all remaining requests belong to the prefix.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec Spec.TlsConn

/-- With a stop state, consume one whole call. Without a stop state,
consume the supplied prefix of the selected call. Each step passes on
the actual host counters, including across generator reseeds. -/
@[expose] public def callAnswers (env : Env) (a : Answers) (stop : Option Rng)
    (g : Rng) (i : Count) (qs : List Request) : List Reply × List Request :=
  match qs with
  | [] => ([],[])
  | q :: tail =>
    if stop = some g then ([],q :: tail)
    else
      match (g.draw env q.1 q.2).run.runFrom a i with
      | (none,_) => ([],q :: tail)
      | (some (bs,next),j) =>
        let out := callAnswers env a stop next j tail
        ((q,bs) :: out.1,out.2)

variable {env : Env} {a : Answers} {g h : Rng} {n : Count}
  {xs : List Reply} {qs : List Request} {stop : Option Rng}

private theorem different {x : Reply}
    (path : Chain env a g n (x :: xs) h)
    (short : Small ((x :: xs).map Prod.fst)) : g ≠ h := by
  rintro rfl
  have limit := short.1
  rw [List.length_map] at limit
  exact Nat.succ_ne_zero _ ((path.advance short).no_return limit)

public theorem call_answers (path : Chain env a g n xs h)
    (short : Small (xs.map Prod.fst))
    (endAt : stop = some h ∨ stop = none ∧ qs = []) :
    callAnswers env a stop g n (xs.map Prod.fst ++ qs) = (xs,qs) := by
  induction path with
  | nil =>
    rcases endAt with rfl | ⟨rfl,rfl⟩
    · cases qs <;> simp [callAnswers]
    · rfl
  | @ask g i source size bs mid j xs h out more ih =>
    have ne : stop ≠ some g := by
      intro eq
      rcases endAt with here | ⟨none,_⟩
      · exact different (.ask out more) short (Option.some.inj (eq.symm.trans here))
      · rw [none] at eq
        contradiction
    have tail := ih (Small.right (u := [(source,size)]) short) endAt
    rw [List.map_cons,List.cons_append,callAnswers,ite_eq_right ne]
    simp only [out,tail]

/-- Recover the replies before incoming event number `index`, starting
with host part `i + 1`. The log supplies only original calls and results.
No traced steps or intermediate states are arguments. -/
@[expose] public def loggedAnswers (addr : Vector UInt8 4) (host : Spec.Host) (i : Nat)
    (s : State) (log : List (Call × Result)) (index : Nat) (requests : List Request) :
    List Reply :=
  match log with
  | [] => []
  | (q,_) :: tail =>
    match (Spec.TlsConn.step addr s q).run.run (host (i+1)) with
    | .loops => []
    | .done (mid,_) =>
      let env : Env := ⟨addr,host (i+1) .clock 0 / 10^9⟩
      let count := mid.events.length - s.events.length
      if index < count then
        (callAnswers env (host (i+1)) none s.rng (fun _ => 0) requests).1
      else
        let out := callAnswers env (host (i+1)) (some mid.rng) s.rng (fun _ => 0) requests
        out.1 ++ loggedAnswers addr host (i+1) mid tail (index-count) out.2

variable {addr : Vector UInt8 4} {host : Spec.Host} {i : Nat} {s last : State}
  {r : Recorder} {log : List (Call × Result)} {t pre post : Trace} {m : Incoming}

public theorem logged_answers (left : Logged r addr host i s log last t)
    (cut : t = pre ++ .incoming m :: post) (short : Small ((replies pre).map Prod.fst)) :
    loggedAnswers addr host i s log (mark pre) ((replies pre).map Prod.fst) = replies pre := by
  induction left generalizing pre with
  | nil => simp at cut
  | @cons i s q ans mid chunk tail last rest orig _ events _ random _ more ih =>
    have count : mid.events.length - s.events.length = mark chunk := by
      rw [events,List.length_append,Nat.add_sub_cancel_left]
      rfl
    have path := chain_of_run random
    rw [loggedAnswers,orig]
    dsimp only
    rw [count]
    rcases locate cut with ⟨u,e,f,le⟩ | ⟨u,e,lt⟩
    · rw [ite_eq_right (Nat.not_lt.mpr le),e,mark_append,Nat.add_sub_cancel_left,
        replies_append,List.map_append]
      rw [e,replies_append,List.map_append] at short
      rw [call_answers path short.left (.inl rfl)]
      exact congrArg (List.append (replies chunk)) (ih f short.right)
    rw [ite_eq_left lt]
    rw [e,replies_append] at path
    obtain ⟨_,front⟩ := path.take
    have eq := call_answers front short (stop := none) (qs := []) (.inr ⟨rfl,rfl⟩)
    rw [List.append_nil] at eq
    rw [eq]

end TlsAuthentication.Targets.Recorder.Progress
