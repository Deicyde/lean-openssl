module

public import TlsAuthentication.Foundations.SignGatesCountStep
public import TlsAuthentication.Foundations.Population
import all TlsAuthentication.Foundations.SignGatesPlan
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Composition

/-!
# Component trace of a signing question

The trace follows the decoded signing answers and the supplied client log.
At position zero the server still prepares the current move. Earlier
successful connects end the trace before that position is reached.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Service Spec.TlsConn Authority.Machine

variable {codes : Components} {limit : Nat} {p : PublicInput} {tape : Bytes}
  {sc : Script} {slots : Nat → Slot} {n depth : Nat} {answers : Bits}
  {log : List (Call × Result)} {op : Oracle.Move}

@[expose] public def questionTrace (codes : Components) (limit : Nat) (p : PublicInput)
    (tape : Bytes) : Script → (Nat → Slot) → Nat → Bits → List (Call × Result) →
      Oracle.Move × List Cost.Code
  | .stop, _, _, _, _ => (idle,[])
  | .corrupt key next, slots, n, answers, log =>
    if n = 0 then (reveal p key,[])
    else
      let out := decode answers
      questionTrace codes limit p tape (next (out.1.getD [])) slots (n-1) out.2 log
  | .server id packet next, slots, n, answers, log =>
    let action := stepTrace codes limit p id (ServiceRun.chunk tape id) (slots id) packet
    if n = 0 then (action.1.2.1,action.2)
    else
      let out := decode answers
      let sent := action.1.2.2 out.1
      let tail := questionTrace codes limit p tape (next sent)
        (ServiceRun.update slots id action.1.1) (n-1) out.2 log
      (tail.1,action.2 ++ tail.2)
  | .client cmd next, slots, n, answers, log =>
    if n = 0 then (idle,[])
    else match log with
      | [] => (idle,[])
      | (_,r) :: tail =>
        if (cmd.call,r) = (Call.connect,Result.ret 1) then (idle,[])
        else questionTrace codes limit p tape (next r) slots (n-1) answers.tail tail

public theorem question_trace
    (path : Branch (questionPlan (publicStep codes limit p) p tape sc slots n answers) log op) :
    (questionTrace codes limit p tape sc slots n answers log).1 = op := by
  induction sc generalizing slots n answers log with
  | stop =>
    rw [questionPlan] at path
    cases path
    rfl
  | corrupt key next ih =>
    rw [questionPlan] at path
    rw [questionTrace.eq_def]
    dsimp only
    by_cases zero : n = 0
    · rw [ite_eq_left zero] at path ⊢
      cases path
      rfl
    rw [ite_eq_right zero] at path ⊢
    exact ih _ path
  | server id packet next ih =>
    have eq := (step_trace codes limit p id (ServiceRun.chunk tape id) (slots id) packet).1
    simp only [questionPlan] at path
    simp only [questionTrace,eq]
    by_cases zero : n = 0
    · rw [ite_eq_left zero] at path ⊢
      cases path
      rfl
    rw [ite_eq_right zero] at path ⊢
    exact ih _ path
  | client cmd next ih =>
    rw [questionPlan] at path
    rw [questionTrace.eq_def]
    dsimp only
    by_cases zero : n = 0
    · rw [ite_eq_left zero] at path ⊢
      cases path
      rfl
    rw [ite_eq_right zero] at path ⊢
    cases path with
    | @ask _ _ r tail _ more =>
      dsimp only at more ⊢
      by_cases done : (cmd.call,r) = (Call.connect,Result.ret 1)
      · rw [ite_eq_left done] at more ⊢
        cases more
        rfl
      rw [ite_eq_right done] at more ⊢
      exact ih r more

public theorem question_calls (bounded : Within depth sc) :
    (questionTrace codes limit p tape sc slots n answers log).2.length ≤
      3 * min (n+1) depth := by
  induction sc generalizing depth slots n answers log with
  | stop => exact Nat.zero_le _
  | corrupt key next ih =>
    cases depth with
    | zero => contradiction
    | succ d =>
      rw [questionTrace.eq_def]
      dsimp only
      split
      · exact Nat.zero_le _
      exact Nat.le_trans (ih _ (bounded _)) (by omega)
  | server id packet next ih =>
    cases depth with
    | zero => contradiction
    | succ d =>
      have price := (step_trace codes limit p id (ServiceRun.chunk tape id) (slots id) packet).2
      simp only [questionTrace]
      split
      · exact Nat.le_trans price (by omega)
      dsimp only
      rw [List.length_append]
      exact Nat.le_trans (Nat.add_le_add price (ih _ (bounded _))) (by omega)
  | client cmd next ih =>
    cases depth with
    | zero => contradiction
    | succ d =>
      rw [questionTrace.eq_def]
      dsimp only
      split
      · exact Nat.zero_le _
      cases log with
      | nil => exact Nat.zero_le _
      | cons pair tail =>
        cases pair
        dsimp only
        split
        · exact Nat.zero_le _
        exact Nat.le_trans (ih _ (bounded _)) (by omega)

end TlsAuthentication.Foundations.Signatures.Order.Observed
