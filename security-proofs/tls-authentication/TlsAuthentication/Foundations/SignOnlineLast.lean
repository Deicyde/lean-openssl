module

public import TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignOnlineContext

/-!
# The final query position always has a constant implementation

Acceptance ends the script at the successful connect. Even if a successful
branch takes every available round, its last request to the signing game
is idle. The separate terminal answer can still depend on all replies.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}

private theorem stop_client (srv : Server S) (plan : ServicePlan S)
    (script : Script) (s : S) (past : List ServerSend) (pending : History)
    {log : List (Call × Result)} {world : World}
    (branch : Branch ((Targets.compile srv script s pending).plan past) log world)
    (ok : (Call.connect,Result.ret 1) ∈ log) :
    ∃ front, rows srv plan script s log = front ++ [skip] := by
  induction script generalizing s past pending log world with
  | stop =>
    rw [Targets.compile, Experiment.Schedule.plan] at branch
    cases branch
    contradiction
  | client cmd next ih =>
    rw [Targets.compile, Experiment.Schedule.plan] at branch
    cases branch with
    | @ask _ _ r tail w rest =>
      dsimp only at rest
      rw [rows]
      split at rest
      · rename_i accepted
        rw [ite_eq_left (Or.inr accepted)]
        exact ⟨[],rfl⟩
      · rename_i rejected
        have more := (List.mem_cons.mp ok).resolve_left (Ne.symm rejected)
        obtain ⟨front,eq⟩ := ih r s (past ++ sends pending) [] rest more
        rw [ite_eq_right (by simp [rejected]),eq]
        exact ⟨skip :: front,rfl⟩
  | corrupt key next ih =>
    rw [Targets.compile] at branch
    obtain ⟨front,eq⟩ := ih _ s past _ branch ok
    rw [rows,eq]
    exact ⟨_ :: front,rfl⟩
  | server id packet next ih =>
    obtain ⟨mid,reply,entries,h⟩ :
        ∃ s' r es, srv.receive s id packet = (s',r,es) := ⟨_,_,_,rfl⟩
    rw [Targets.compile,h] at branch
    obtain ⟨front,eq⟩ := ih reply mid past (pending ++ entries) branch ok
    rw [rows,h]
    dsimp only
    rw [eq]
    exact ⟨_ :: front,rfl⟩

public theorem last_idle (env : Conditional.Environment d plan en q)
    {i : Nat} (last : i+1 = a.val.length) (u : Supported d plan q a z) :
    needed i u = idle := by
  obtain ⟨u,hw,hit⟩ := u
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,state,t,b,w,cap,_⟩ := hit
  have trace : Recorded d plan a z u x w := ⟨hw,fixed,run,yes,state,t,b,cap⟩
  obtain ⟨front,eq⟩ := stop_client d.server plan (d.game.script a u) (d.initial u)
    [] [] (execute_iff.mp run).1 yes
  change actualRows d plan a u x = front ++ [skip] at eq
  have len := calls_length (plan := plan) a u x
  have index : i < (calls d plan a u x).length := by omega
  rw [needed,live,Synthesis.tape_eq _ cell run,policy_eq env trace,target,nextMove,
    List.getElem?_eq_getElem index,Option.map_some,Option.getD_some]
  generalize found : (calls d plan a u x)[i] = entry
  have get := (List.getElem?_eq_getElem index).trans (congrArg some found)
  simp only [calls,eq,List.length_append,List.length_singleton] at len get
  by_cases real : i < front.length+1
  · have atEnd : i = front.length := by omega
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
      atEnd, Nat.sub_self] at get
    cases get
    rfl
  rw [List.getElem?_append_right (by simp; omega)] at get
  rw [(List.mem_replicate.mp (List.mem_of_getElem? get)).2]
  rfl

public theorem last_request (env : Conditional.Environment d plan en q)
    {i : Nat} (last : i+1 = a.val.length) (r : Round) :
    DigestRequest q (lines r [] (live i : Supported d plan q a z → Bits)) (needed i) := by
  have eq : (needed i : Supported d plan q a z → Oracle.Move) = fun _ => idle :=
    funext (last_idle env last)
  rw [eq]
  refine ⟨fun j => constant _ _ _ (idle.tag.testBit j.val),
    fun j => constant _ _ _ (idle.index.testBit j.val),?_,?_⟩
  · obtain ⟨off,h⟩ := constant r [] (live i : Supported d plan q a z → Bits) false
    exact ⟨off,off,fun u => ⟨h u,h u⟩⟩
  intro j b
  exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

/-- No semantic or layout condition on the last query, even if it is
the only query slot. The final answer remains a distinct instruction. -/
public theorem compile_before_last (env : Conditional.Environment d plan en q)
    (rs : Program) (depth : rs.length = a.val.length)
    (price : ∀ r ∈ rs, r.size ≤ q.endpoint)
    (bill : 64*size rs + 3*(rs.length*q.endpoint) + 208*q.endpoint ≤ 8*q.work)
    (queryLines : ∀ i (hi : i+1 < rs.length), ∃ pins,
      DigestRequest q (lines (rs[i]'(by omega)) pins (live i : Supported d plan q a z → Bits)) (needed i))
    (answerLines : ∃ (r s : Round) (pins more : List Nat),
      r.size ≤ q.endpoint ∧ s.size ≤ q.endpoint ∧
      DigestRequest q (lines r pins (live a.val.length : Supported d plan q a z → Bits))
        (needed a.val.length) ∧
      Packet (lines s more (live a.val.length : Supported d plan q a z → Bits)) 65535
        (fun u => (needed a.val.length u).right)) :
    Compiled d plan q a z := by
  refine compile_digest env rs depth price bill ?_ answerLines
  intro i hi
  by_cases early : i+1 < rs.length
  · exact queryLines i early
  exact ⟨[],last_request env (by omega) rs[i]⟩

end TlsAuthentication.Foundations.Signatures.Order.Online
