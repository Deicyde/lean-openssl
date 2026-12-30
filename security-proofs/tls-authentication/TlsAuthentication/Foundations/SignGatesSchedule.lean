module

public import TlsAuthentication.Foundations.SignGatesCount
import all TlsAuthentication.Foundations.SignGatesCountStep
import all TlsAuthentication.Foundations.SignGatesCountPath
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary

/-!
# A fixed order of public service components

At each server visit the only possible calls, in order, are the chooser,
exchange and hello circuits. Skipping unused components yields the trace
for any supplied path and any sequence of answers.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Service Spec.TlsConn Authority.Machine

variable {codes : Components} {slots n depth : Nat} {program : Program} {tape : Bytes}
  {p : PublicInput} {bits : Bits} {log : List (Call × Result)}
  {sc : Script} {state : Nat → Slot}

@[expose] public def roster (codes : Components) (rounds : Nat) : List Cost.Code :=
  (List.replicate rounds [codes.choose,codes.exchange,codes.hello]).flatten

public theorem roster_succ (codes : Components) (k : Nat) :
    roster codes (k+1) = [codes.choose,codes.exchange,codes.hello] ++ roster codes k := by
  rw [roster,List.replicate_succ,List.flatten_cons,roster]

public theorem roster_length (codes : Components) (k : Nat) :
    (roster codes k).length = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [roster_succ,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    rfl

public theorem roster_mono {i j : Nat} (le : i ≤ j) :
    (roster codes i).Sublist (roster codes j) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | step _ ih =>
    rw [roster_succ]
    exact ih.trans (List.sublist_append_right _ _)

private theorem issue_schedule (hello exchange : Cost.Code) (p : PublicInput) (id : Nat)
    (slot : Slot) (draft : Draft) (tape : Bytes) :
    (issueTrace hello exchange p id slot draft tape).2.Sublist [exchange,hello] := by
  simp only [issueTrace]
  split
  · exact List.nil_sublist _
  split
  · exact List.nil_sublist _
  split
  · exact List.Sublist.cons_cons _ (List.nil_sublist _)
  split
  · exact List.Sublist.cons_cons _ (List.nil_sublist _)
  exact List.Sublist.refl _

public theorem step_schedule (codes : Components) (slots : Nat) (p : PublicInput)
    (id : Nat) (tape : Bytes) (slot : Slot) (packet : Bytes) :
    (stepTrace codes slots p id tape slot packet).2.Sublist
      [codes.choose,codes.exchange,codes.hello] := by
  simp only [stepTrace]
  split
  · split
    · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons_cons _ (issue_schedule _ _ _ _ _ _ _)
  exact List.nil_sublist _

public theorem question_schedule (bounded : Within depth sc) :
    (questionTrace codes slots p tape sc state n bits log).2.Sublist
      (roster codes (min (n+1) depth)) := by
  induction sc generalizing depth state n bits log with
  | stop => exact List.nil_sublist _
  | corrupt key next ih =>
    cases depth with
    | zero => contradiction
    | succ d =>
      rw [questionTrace]
      split
      · exact List.nil_sublist _
      exact (ih _ (bounded _)).trans (roster_mono (by omega))
  | server id packet next ih =>
    cases depth with
    | zero => contradiction
    | succ d =>
      have first := step_schedule codes slots p id (ServiceRun.chunk tape id) (state id) packet
      simp only [questionTrace]
      split
      · rw [show min (n+1) (d+1) = 0+1 by omega,roster_succ]
        exact first.trans (List.sublist_append_left _ _)
      dsimp only
      rw [show min (n+1) (d+1) = min (n-1+1) d + 1 by omega,roster_succ]
      exact first.append (ih _ (bounded _))
  | client cmd next ih =>
    cases depth with
    | zero => contradiction
    | succ d =>
      rw [questionTrace.eq_def]
      dsimp only
      split
      · exact List.nil_sublist _
      cases log with
      | nil => exact List.nil_sublist _
      | cons pair tail =>
        cases pair
        dsimp only
        split
        · exact List.nil_sublist _
        exact (ih _ (bounded _)).trans (roster_mono (by omega))

public theorem scheduled :
    (componentTrace codes slots program tape p n bits log).2.Sublist
      (roster codes (min (n+1) program.length)) :=
  question_schedule (run_within p program _ (Nat.le_refl _))

end TlsAuthentication.Foundations.Signatures.Order.Observed
