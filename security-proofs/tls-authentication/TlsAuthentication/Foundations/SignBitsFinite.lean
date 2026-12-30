module

public import TlsAuthentication.Foundations.SignBitsPatterns

/-! # Finite representatives of a probability excess

Minimize the number of actual branch executions whose projected
probability still exceeds the primitive allowance. Two positions of
such a list never share both seed and signing blocks. There is no
uniformity assumption on the weights of sample-space atoms.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

open Composition Experiment Targets.Recorder
variable {A : Type} {row : A → Supported d plan q a z} {ε : Rat} {flag : Bool}

variable {xs : List (Branch d plan q a z flag)}


@[expose] public noncomputable def weight (en : Enrollment Ω) (xs : List (Branch d plan q a z flag)) :=
  d.law.probability (Projects en (liftRow ∘ xs.get))

@[expose] public def Minimal (en : Enrollment Ω) (ε : Rat)
    (xs : List (Branch d plan q a z flag)) : Prop :=
  ε < weight en xs ∧
    ∀ ys : List (Branch d plan q a z flag), ys.length < xs.length → weight en ys ≤ ε

private theorem extract (bad : ε < d.law.probability (Credit.CellDemand d plan en q a z flag)) :
    ∃ xs : List (Branch d plan q a z flag), ε < weight en xs := by
  classical
  let P := fun v => d.law.support v ∧ advice d plan v = z ∧ Credit.Need d q a flag v
  let atoms := (d.law.weights.map Prod.fst).filter (fun v => decide (P v))
  have ok : ∀ u ∈ atoms, P u := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  let rows : List (Branch d plan q a z flag) := atoms.attachWith P ok
  have full (u : Branch d plan q a z flag) : ∃ i, rows.get i = u := by
    apply List.get_of_mem
    rw [List.mem_attachWith ok]
    obtain ⟨n,hn,_⟩ := u.property.1
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(u.val,n),hn,rfl⟩,decide_eq_true u.property⟩
  refine ⟨rows,?_⟩
  unfold weight
  rw [d.law.probability_congr (Q := Credit.CellDemand d plan en q a z flag) (by
    intro ω _
    rw [← projected]
    constructor
    · rintro ⟨i,seed,tapes⟩
      exact ⟨rows.get i,seed,tapes⟩
    rintro ⟨u,seed,tapes⟩
    obtain ⟨i,rfl⟩ := full u
    exact ⟨i,seed,tapes⟩)]
  exact bad

private theorem minimize (bad : ε < weight en xs) :
    ∃ ys : List (Branch d plan q a z flag), Minimal en ε ys := by
  suffices ∀ n, ∀ us : List (Branch d plan q a z flag), us.length = n →
      ε < weight en us → ∃ ys : List (Branch d plan q a z flag), Minimal en ε ys from
    this _ xs rfl bad
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro us len high
    by_cases better : ∃ vs : List (Branch d plan q a z flag),
        vs.length < n ∧ ε < weight en vs
    · obtain ⟨vs,lt,large⟩ := better
      exact ih _ lt vs rfl large
    exact ⟨us,high,fun vs lt => Rat.not_lt.mp fun large =>
      better ⟨vs,by omega,large⟩⟩

public theorem representative (bad : Credit.CellExcess d plan en q ε a z flag) :
    ∃ xs : List (Branch d plan q a z flag), Minimal en ε xs := by
  obtain ⟨us,high⟩ := extract bad.supported
  exact minimize high

public theorem Minimal.unique (h : Minimal en ε xs) (i j : Fin xs.length)
    (seed : en.seed (xs.get i).val = en.seed (xs.get j).val)
    (tapes : signingTapes d plan (xs.get i).val = signingTapes d plan (xs.get j).val) :
    i = j := by
  apply Classical.byContradiction
  intro neq
  let rest := xs.eraseIdx i.val
  have short : rest.length < xs.length := by
    rw [List.length_eraseIdx_of_lt i.isLt]
    omega
  have keep (k : Fin xs.length) (other : k ≠ i) : ∃ t, rest.get t = xs.get k := by
    apply List.get_of_mem
    exact List.mem_eraseIdx_iff_getElem.mpr ⟨k.val,k.isLt,fun e => other (Fin.ext e),rfl⟩
  have le := d.law.probability_le_add (P := Projects en (liftRow ∘ xs.get))
    (Q := Projects en (liftRow ∘ rest.get)) (Bad := fun _ => False) (by
      rintro ω _ _ ⟨k,hk,sk⟩
      by_cases same : k = i
      · subst k
        obtain ⟨t,ht⟩ := keep j (Ne.symm neq)
        refine ⟨t,?_,?_⟩ <;> simp only [Function.comp_apply,ht]
        · exact seed.symm.trans hk
        exact tapes.symm.trans sk
      obtain ⟨t,ht⟩ := keep k same
      refine ⟨t,?_,?_⟩ <;> simp only [Function.comp_apply,ht]
      · exact hk
      exact sk)
  rw [d.law.probability_false,Rat.add_zero] at le
  exact Rat.not_le.mpr h.1 (Rat.le_trans le (h.2 rest short))

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
