module

public import TlsAuthentication.Foundations.SignBitsPrice
public import TlsAuthentication.Foundations.SignBranchCell
import all TlsAuthentication.Foundations.SignSynthesis

/-! # Charging arbitrary subsets of the signing experiment

One fixed program suffices on a family of representatives. Membership
of a representative in the family may use the full execution. Neither
that information nor the selector is supplied to the program.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

open Composition Experiment Targets.Recorder
variable {A : Type} {row : A → Supported d plan q a z} {ε : Rat} {flag : Bool}

@[expose] public def Projects (en : Enrollment Ω)
    (row : A → Supported d plan q a z) (ω : Ω) : Prop :=
  ∃ u, en.seed (row u).val = en.seed ω ∧
    signingTapes d plan (row u).val = signingTapes d plan ω

private theorem earns (env : Conditional.Environment d plan en q)
    (p : Oracle.Player) (shape : p.queries.length = a.val.length)
    (u : Supported d plan q a z)
    (eval : ∀ i c, (p.queries ++ [p.final])[i]? = some c →
      Oracle.eval c (live i u) = needed i u) :
    Credit.CellEarned d plan en p
      (fun seed => scheduledOrder _ _ (order d plan en a z seed)) u.val := by
  obtain ⟨ω,hw,hit⟩ := u
  obtain ⟨x,run,yes,fresh,last,t,b,w,cap,allowed,new⟩ := hit.2.2
  have recorded : Recorded d plan a z ω x w :=
    ⟨hw,hit.1,run,yes,last,t,b,cap⟩
  have agree (i : Nat) (c : Oracle.Instruction) (found : (p.queries ++ [p.final])[i]? = some c) :
      Oracle.eval c (feed d plan a ω x i) = target d plan a ω x w i := by
    have h := eval i c found
    rw [needed,live,Synthesis.tape_eq _ hit run,policy_eq env recorded] at h
    exact h
  have len := shape.trans (calls_length (plan := plan) a ω x).symm
  have dialogue := of_evaluations (m := terminal (d.publicInput ω) w)
    (past := initialBits (d.publicInput ω)) len (by
      intro i c found
      have hi := (List.getElem?_eq_some_iff.mp found).choose
      exact agree i c (by rw [List.getElem?_append_left hi,found]))
  refine dialogue_win env hw cap fresh allowed new
    (checked env hw hit.1 run yes dialogue).2 ?_
  have final := eval a.val.length p.final (by
    rw [← shape,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl)
  rw [needed,live,Synthesis.tape_eq _ hit run] at final
  rw [shape]
  change Copies _ _ (Oracle.eval _ (feed d plan a ω x a.val.length))
  rw [final]
  exact policy_final env recorded allowed

public theorem mass (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (budget : Paid d.limits q depth base width)
    (small : LengthBound d plan q width)
    (asks : ∀ i, i < a.val.length → On row depth base i 0)
    (answer : On row depth base a.val.length width) :
    d.law.probability (Projects en row) ≤ ε := by
  obtain ⟨p,cost,shape,out⟩ := program env budget small asks answer
  let perm := fun seed => scheduledOrder plan.slots en.signWidth (order d plan en a z seed)
  have bound := Credit.cell_earned_le env game p
    ⟨Nat.le_trans (Nat.le_of_eq shape) a.property.1,cost⟩ perm
  have h := d.law.probability_le_add (P := Projects en row)
    (Q := Credit.CellEarned d plan en p perm) (Bad := fun _ => False) (by
      rintro ω hw _ ⟨u,seed,tapes⟩
      have win := earns env p shape (row u) (out u)
      unfold Credit.CellEarned at win ⊢
      rw [← seed,← tapes]
      exact (with_tape_eq env.registry p _ (row u).property.1 hw seed).mp win)
  rw [d.law.probability_false,Rat.add_zero] at h
  exact Rat.le_trans h bound

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
