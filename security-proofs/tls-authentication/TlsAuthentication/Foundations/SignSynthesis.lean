module

public import TlsAuthentication.Foundations.SignSynthesisRound

/-!
# A finite circuit for the complete adaptive signature policy

The construction is per attacker and advice, before the coins are sampled.
It charges every query, every repeated wire description and the terminal
instruction. The size can be large. Checking it fits the original budget
is a separate numerical condition.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Synthesis
open Targets Targets.Recorder Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d} {ε : Rat}

@[expose] public noncomputable def work (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) : Nat :=
  ((List.range (a.val.length+1)).map (roundWork d plan q a z)).sum

private theorem charge {ops : Nat → Oracle.Instruction} {price : Nat → Nat}
    (ok : ∀ i, (ops i).size ≤ price i) (is : List Nat) :
    ((is.map ops).map Oracle.Instruction.size).sum ≤ (is.map price).sum := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (ok i) ih

private theorem position {ops : Nat → Oracle.Instruction} {i n : Nat} {c : Oracle.Instruction}
    (found : ((List.range n).map ops ++ [ops n])[i]? = some c) : ops i = c := by
  rw [← List.map_singleton (f := ops),← List.map_append,← List.range_succ] at found
  have hi := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_map,List.length_range] at hi
  rw [List.getElem?_map,List.getElem?_range hi,Option.map_some] at found
  exact Option.some.inj found

public theorem program (env : Conditional.Environment d plan en q) (a : d.Attacker)
    (z : Advice d) : ∃ p : Oracle.Player,
    (p.queries.map Oracle.Instruction.size).sum + p.final.size ≤ work d plan q a z ∧
    p.queries.length = a.val.length ∧
    ∀ ω, d.law.support ω → Cell d plan (instrument actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      ∀ i c, (p.queries ++ [p.final])[i]? = some c →
      Oracle.eval c (feed d plan a ω x i) =
        policy d plan a z i (wire (feed d plan a ω x i)) := by
  let ops := fun i => (round env a z i).choose
  have ok := fun i => (round env a z i).choose_spec
  refine ⟨⟨(List.range a.val.length).map ops,ops a.val.length⟩,?_,?_,?_⟩
  · unfold work
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    exact Nat.add_le_add (charge (ops := ops) (fun i => (ok i).1) _) (ok _).1
  · simp only [List.length_map,List.length_range]
  intro ω hw hit x run i c found
  have eq : ops i = c := position (ops := ops) (n := a.val.length) found
  rw [← eq]
  exact (ok i).2 ω hw hit x run

public theorem compiled (env : Conditional.Environment d plan en q)
    (fits : work d plan q a z ≤ q.work) : Compiled d plan q a z := by
  obtain ⟨p,bill,ok⟩ := program env a z
  exact ⟨p,Nat.le_trans bill fits,ok⟩

public theorem covers (env : Conditional.Environment d plan en q)
    (fits : work d plan q a z ≤ q.work) : Covers d plan en q (instrument actual) a z :=
  (compiled env fits).actual_covers env

public theorem residual (env : Conditional.Environment d plan en q)
    (bill : 0 < ε → ε < 1 → ∀ a z,
      q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length →
      ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit →
      work d plan q a z ≤ q.work) : Residual d plan en q (instrument actual) ε := by
  intro pos small a z large mass
  exact covers env (bill pos small a z large mass)

end TlsAuthentication.Foundations.Signatures.Order.Synthesis
