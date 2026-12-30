module

public import TlsAuthentication.Foundations.SignBitsContact

/-! # Where a probability excess would force conflicting executions

This deduction applies to any set of representatives whose projection
has too much probability. In particular the two branches need not use
the same rows or the same program. The last question, right-hand fields
of all questions and common message prefix are eliminated unconditionally.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

open Composition Experiment Targets.Recorder
variable {A : Type} {row : A → Supported d plan q a z} {ε : Rat} {flag : Bool}

@[expose] public def Obstruction (row : A → Supported d plan q a z)
    (depth base width : Nat) : Prop :=
  ((∃ i, Relevant row i ∧
      Difficult depth base (live i ∘ row) (control q (needed i ∘ row))) ∨
    Difficult depth base (live a.val.length ∘ row)
      (right width (needed a.val.length ∘ row)))

public theorem obstruction (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (budget : Paid d.limits q depth base width)
    (small : LengthBound d plan q width)
    (bad : ε < d.law.probability (Projects en row)) :
    Obstruction row depth base width := by
  apply Classical.byContradiction
  intro no
  have front (i : Nat) (hi : i ≤ a.val.length) :
      Testable depth base (live i ∘ row) (left q (needed i ∘ row)) := by
    by_cases off : ¬ Relevant row i
    · exact constant_left (fun u v =>
        (skipped env hi off u).trans (skipped env hi off v).symm)
    have ok : Testable depth base (live i ∘ row) (control q (needed i ∘ row)) := by
      apply Classical.byContradiction
      exact fun h => no (.inl ⟨i,Classical.byContradiction off,difficult_iff.mpr h⟩)
    obtain ⟨c,bound,simple⟩ := ok
    exact ⟨c,bound,expand (fun u => Online.format_needed env hi (row u)) simple⟩
  apply Rat.not_le.mpr bad
  apply mass env game budget small
  · intro i hi
    refine ⟨front i (Nat.le_of_lt hi),constant_right ?_⟩
    intro u v
    exact (Online.question_size env hi (row u)).2.2.2.trans
      (Online.question_size env hi (row v)).2.2.2.symm
  exact ⟨front _ (Nat.le_refl _),Classical.byContradiction
    (fun h => no (.inr (difficult_iff.mpr h)))⟩

public abbrev Branch (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) (flag : Bool) :=
  { u : Ω // d.law.support u ∧ advice d plan u = z ∧ Credit.Need d q a flag u }

@[expose] public def liftRow (u : Branch d plan q a z flag) : Supported d plan q a z :=
  ⟨u.val,u.property.1,u.property.2.1,Credit.need_sub u.property.2.2⟩

public theorem projected (u : Ω) :
    Projects en (liftRow : Branch d plan q a z flag → _) u ↔
      Credit.CellDemand d plan en q a z flag u := by
  constructor
  · rintro ⟨⟨v,hv,same,hit⟩,seed,tapes⟩
    exact ⟨v,hv,same,hit,seed,tapes⟩
  rintro ⟨v,hv,same,hit,seed,tapes⟩
  exact ⟨⟨v,hv,same,hit⟩,seed,tapes⟩

public theorem branch_conflict (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (budget : Paid d.limits q depth base width)
    (small : LengthBound d plan q width)
    (bad : Credit.CellExcess d plan en q ε a z flag) :
    Obstruction (liftRow : Branch d plan q a z flag → _) depth base width := by
  apply obstruction env game budget small
  rw [d.law.probability_congr (Q := Credit.CellDemand d plan en q a z flag)
    (fun u _ => projected u)]
  exact bad.supported

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
