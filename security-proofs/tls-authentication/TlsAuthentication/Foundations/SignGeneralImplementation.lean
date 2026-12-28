module

public import TlsAuthentication.Foundations.SignGeneralPolicy

/-! # From the common wire function to the original selective reduction

This last interface isolates the unresolved circuit-size question.
The charged implementation need only agree on its actually reachable
wire inputs. Every transition and the final payload then follow from
the unchanged deployment and recorder.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Targets.Recorder Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

public theorem of_evaluations {us : List Oracle.Instruction} {rs : List Row}
    {past : Bits} {m : Oracle.Move} (length : us.length = rs.length)
    (agree : ∀ i c, us[i]? = some c →
      Oracle.eval c (past ++ replies rs i) = nextMove rs m i) :
    Follows past us rs (past ++ replies rs us.length) := by
  induction us generalizing past rs with
  | nil =>
    cases rs with
    | nil =>
      simp only [replies,List.length_nil,List.take_zero,List.flatMap_nil,List.append_nil]
      exact .nil
    | cons _ _ => cases length
  | cons c cs ih =>
    cases rs with
    | nil => cases length
    | cons r rs =>
      have head := agree 0 c rfl
      simp only [replies,List.take_zero,List.flatMap_nil,List.append_nil] at head
      have tail (j : Nat) (v : Oracle.Instruction) (eq : cs[j]? = some v) :
          Oracle.eval v ((past ++ r.2) ++ replies rs j) = nextMove rs m j := by
        have e := agree (j+1) v eq
        simpa only [replies,nextMove,List.take_succ_cons,List.flatMap_cons,List.append_assoc,
          List.getElem?_cons_succ] using e
      have follows := ih (Nat.succ.inj length) tail
      refine .cons head ?_
      simpa only [replies,List.length_cons,List.take_succ_cons,List.flatMap_cons,List.append_assoc]
        using follows

public theorem policy_covers (env : Conditional.Environment d plan en q) (player : Oracle.Player)
    (work : (player.queries.map Oracle.Instruction.size).sum + player.final.size ≤ q.work)
    (shape : player.queries.length = a.val.length)
    (implementation : ∀ ω, d.law.support ω → Cell d plan (instrument actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      ∀ i c, (player.queries ++ [player.final])[i]? = some c →
      Oracle.eval c (feed d plan a ω x i) =
        policy d plan a z i (wire (feed d plan a ω x i))) :
    Covers d plan en q (instrument actual) a z := by
  apply covers env player work shape
  intro ω hw hit x run last t b w cap allowed _
  have recorded : Recorded d plan a z ω x w :=
    ⟨hw,hit.1,run,by
      obtain ⟨y,run',ok,_⟩ := hit.2.2
      obtain rfl := Spec.Partial.done.inj (run.symm.trans run')
      exact ok,last,t,b,cap⟩
  have realize := implementation ω hw hit x run
  have length : player.queries.length = (calls d plan a ω x).length :=
    shape.trans (calls_length _ _ _).symm
  refine ⟨_,of_evaluations (m := terminal (d.publicInput ω) w) length ?_,?_⟩
  · intro i c found
    have hi := (List.getElem?_eq_some_iff.mp found).choose
    have present : (player.queries ++ [player.final])[i]? = some c := by
      rw [List.getElem?_append_left hi,found]
    exact (realize i c present).trans (policy_eq env recorded i)
  · have present : (player.queries ++ [player.final])[a.val.length]? = some player.final := by
      rw [← shape,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    rw [shape]
    change Copies _ _ (Oracle.eval _ (feed d plan a ω x a.val.length))
    rw [realize _ _ present]
    exact policy_final env recorded allowed

end TlsAuthentication.Foundations.Signatures.Order
