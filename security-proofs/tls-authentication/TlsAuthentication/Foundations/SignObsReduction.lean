module

public import TlsAuthentication.Foundations.SignObsOutput
public import TlsAuthentication.Foundations.SignObsMass
public import TlsAuthentication.Foundations.SignRunIdle
public import TlsAuthentication.Foundations.SignBitsReduction

/-! # Size obligations for replay on the live oracle tape

The functions tested here are the same on every choice of a family.
The tests themselves can depend on the family. A family too heavy
for the primitive allowance must defeat every funded allocation.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}

variable {row : A → Supported d plan q a z} {i : Nat}
open Experiment Targets.Recorder
open Spec.TlsConn (VerifiedImplementation)

variable {r : Recorder} {e : Advantages} {v : VerifiedImplementation d.address}
  {ε : Rat} {flag : Bool}

@[expose] public def Failure (row : A → Supported d plan q a z) (depth base : Nat) :=
  (∃ i, i < a.val.length ∧ Relevant row i ∧
    Difficult depth base (live i ∘ row) (controls q (queries row i))) ∨
  Difficult depth base (live a.val.length ∘ row) (controls q (outputs row)) ∨
  Difficult depth base (live a.val.length ∘ row) (right 2048 (outputs row))

@[expose] public def Hard (row : A → Supported d plan q a z) :=
  ∀ depth base, Funded d.limits q depth base → Failure row depth base

public theorem instructions (env : Conditional.Environment d plan en q)
    (cap : Funded d.limits q depth base) (ok : ¬ Failure row depth base) :
    (∀ i, i < a.val.length → Asked row i (askBill q.endpoint depth base)) ∧
    Answered row (lastBill q.endpoint depth base) := by
  constructor
  · intro i hi
    by_cases contact : Relevant row i
    · apply ask env cap hi
      apply query_head env hi
      exact Classical.byContradiction fun bad =>
        ok (.inl ⟨i,hi,contact,difficult_iff.mpr bad⟩)
    exact idle_ask env cap hi contact
  apply answer env cap
  · apply output_head env
    exact Classical.byContradiction fun bad => ok (.inr (.inl (difficult_iff.mpr bad)))
  apply output_body env
  exact Classical.byContradiction fun bad => ok (.inr (.inr (difficult_iff.mpr bad)))

public theorem hard (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (large : ε < d.law.probability (Projects en row)) : Hard row := by
  intro depth base cap
  apply Classical.byContradiction
  intro ok
  obtain ⟨asks,last⟩ := instructions env cap ok
  exact Rat.not_le.mpr large (mass env game cap asks last)

public theorem Hard.standard (env : Conditional.Environment d plan en q)
    (h : Hard row) : Failure row 5 24000 :=
  h _ _ (funded env.cost)

public theorem Hard.numerical {row : A → Supported d plan Calibration.resources a z}
    (network : d.limits = Calibration.network)
    (h : Hard row) : Failure row 30 Calibration.resources.endpoint :=
  h _ _ (by rw [network]; exact calibrated)

public theorem need_or_conflict (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (a : d.Attacker) (flag : Bool) :
    d.law.probability (Credit.Need d q a flag) ≤ ε ∨
    ∃ (z : Advice d) (xs : List (Branch d plan q a z flag)),
      Credit.CellExcess d plan en q ε a z flag ∧ Minimal en ε xs ∧ Hard (liftRow ∘ xs.get) := by
  rcases Credit.need_or_cell env game a flag with le | ⟨z,cell⟩
  · exact .inl le
  obtain ⟨xs,h⟩ := representative cell
  exact .inr ⟨z,xs,cell,h,hard env game h.1⟩

public theorem signature_or_conflict (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hr : Recording d r) (v : VerifiedImplementation d.address) :
    d.game.SignatureBound r (budget d v plan q e) ∨
    ∃ (a : d.Attacker) (z : Advice d) (xs : List (Branch d plan q a z false)),
      Credit.CellExcess d plan en q e.signature a z false ∧
      Minimal en e.signature xs ∧ Hard (liftRow ∘ xs.get) := by
  by_cases ok : ∀ a, d.law.probability (Credit.Need d q a false) ≤ e.signature
  · exact .inl (Credit.signature env v hr ok)
  obtain ⟨a,bad⟩ := Classical.not_forall.mp ok
  obtain ⟨z,cell⟩ := Credit.cell_of_excess env game (Rat.not_le.mp bad)
  obtain ⟨xs,h⟩ := representative cell
  exact .inr ⟨a,z,xs,cell,h,hard env game h.1⟩


end TlsAuthentication.Foundations.Signatures.Order.Observed
