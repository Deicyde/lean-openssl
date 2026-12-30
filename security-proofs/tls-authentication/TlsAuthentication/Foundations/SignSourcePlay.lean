module

public import TlsAuthentication.Foundations.SignSourceGate

/-!
# Running the mixed simulator against the original signing oracle

The same register assignment serves the entire advice cell. Substituting
one key-equivalent query transfers the recorded answer and the counter
for the next query, including a failed signing call. In particular the
terminal verifier sees exactly the full chronological reply tape.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

public theorem replay {srv : Server S} {s : S} {p : PublicInput} {coins : Nat → Bytes}
    {slots i : Nat} {log : History} {us : List Oracle.Instruction} {rs : List Row}
    {past : Bits} {m : Oracle.Move}
    (valid : ValidRows srv s p log coins slots i rs)
    (length : us.length = rs.length)
    (agree : ∀ j c, us[j]? = some c →
      Same p (Oracle.eval c (past ++ replies rs j)) (nextMove rs m j)) :
    Dialogue srv s p log coins slots i past us (past ++ replies rs us.length) := by
  induction valid generalizing us past with
  | nil =>
    cases us with
    | nil =>
      simp only [replies,List.length_nil,List.take_zero,List.flatMap_nil,List.append_nil]
      exact .nil _ _
    | cons => contradiction
  | @cons i k row rs ans _ ih =>
    cases us with
    | nil => contradiction
    | cons c cs =>
      have head := agree 0 c rfl
      simp only [replies,List.take_zero,List.flatMap_nil,List.append_nil] at head
      have tail (j : Nat) (v : Oracle.Instruction) (eq : cs[j]? = some v) :
          Same p (Oracle.eval v ((past ++ row.2) ++ replies rs j)) (nextMove rs m j) := by
        have e := agree (j+1) v eq
        simpa only [replies,nextMove,List.take_succ_cons,List.flatMap_cons,List.append_assoc,
          List.getElem?_cons_succ] using e
      have rest := ih (Nat.succ.inj length) tail
      refine .cons (head.answer ans) ?_
      simpa only [replies,List.length_cons,List.take_succ_cons,List.flatMap_cons,List.append_assoc]
        using rest

public theorem play (env : Conditional.Environment d plan en q)
    (player : Oracle.Player)
    (cost : Oracle.Eligible (q.limits d.limits.rounds) player)
    (depth : player.queries.length = a.val.length)
    (queries : ∀ ω, d.law.support ω → Cell d plan (instrument Recorder.actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      ∀ i c, player.queries[i]? = some c →
        Same (d.publicInput ω) (Oracle.eval c (feed d plan a ω x i))
          (atRound d plan a z ω x i))
    (last : ∀ ω, d.law.support ω → Cell d plan (instrument Recorder.actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      let m := Oracle.eval player.final (feed d plan a ω x a.val.length)
      let n := atRound d plan a z ω x a.val.length
      m.tag = n.tag ∧ keyAt (d.publicInput ω) m.index = keyAt (d.publicInput ω) n.index ∧
        m.left = n.left ∧ m.right = n.right) :
    Covers d plan en q (instrument Recorder.actual) a z := by
  refine ⟨fun seed => scheduledOrder _ _ (order d plan en a z seed),player,cost,?_⟩
  intro ω hw hit
  have live := hit
  obtain ⟨adv,_,x,run,yes,fresh,endState,t,b,w,cap,allowed,new⟩ := hit
  have recd : Recorded d plan a z ω x w := ⟨hw,adv,run,yes,endState,t,b,cap⟩
  have valid := actual_valid env hw adv run yes
  have chronological := pad valid (a.val.length - (actualRows d plan a ω x).length)
  have size : player.queries.length = (calls d plan a ω x).length :=
    depth.trans (calls_length _ _ _).symm
  have agree (i : Nat) (c : Oracle.Instruction) (present : player.queries[i]? = some c) :
      Same (d.publicInput ω) (Oracle.eval c (feed d plan a ω x i))
        (target d plan a ω x w i) := by
    rw [← policy_eq env recd]
    exact queries ω hw live x run i c present
  have executeAll := replay (m := terminal (d.publicInput ω) w)
    (past := initialBits (d.publicInput ω)) chronological size agree
  rw [depth] at executeAll
  obtain ⟨tag,key,left,right⟩ := last ω hw live x run
  exact dialogue_win env hw cap fresh allowed new executeAll
    (copies_alias (policy_final env recd allowed) tag key left right)

end TlsAuthentication.Foundations.Signatures.Order.Source
