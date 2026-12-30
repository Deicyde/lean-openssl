module

public import TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsProgram

/-!
# One charged adaptive player for the entire family

The instruction at each index is chosen once. Its runtime inputs are
the public tape and prior oracle replies. Aliases may vary across rows
as only the resolved key matters for the signing oracle.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base : Nat}
  {row : A → Supported d plan q a z}

public theorem player (_env : Conditional.Environment d plan en q)
    (cap : Funded d.limits q depth base)
    (asks : ∀ i, i < a.val.length → Asked row i (askBill q.endpoint depth base))
    (last : Answered row (lastBill q.endpoint depth base)) :
    ∃ p : Oracle.Player, Oracle.Eligible (q.limits d.limits.rounds) p ∧
      p.queries.length = a.val.length ∧
      (∀ u i c, p.queries[i]? = some c → Source.Same (publicAt row u)
        (Oracle.eval c (live i (row u))) (needed i (row u))) ∧
      (∀ u, let out := Oracle.eval p.final (live a.val.length (row u))
            let goal := needed a.val.length (row u)
            out.tag = goal.tag ∧ Source.keyAt (publicAt row u) out.index =
              Source.keyAt (publicAt row u) goal.index ∧ out.left = goal.left ∧
              out.right = goal.right) := by
  obtain ⟨final,fee,answer⟩ := last
  let mk := fun i : Fin a.val.length => asks i.val i.isLt
  let qs := List.ofFn (fun i => (mk i).choose)
  have len : qs.length = a.val.length := List.length_ofFn
  refine ⟨⟨qs,final⟩,⟨Nat.le_trans (Nat.le_of_eq len) a.property.1,?_⟩,len,?_,answer⟩
  · have total := BitsTest.sumBound qs (askBill q.endpoint depth base) (by
      intro op h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact (mk i).choose_spec.1)
    rw [len] at total
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans total
      (Nat.mul_le_mul_right _ a.property.1)) fee) cap.2.2
  intro u i c found
  change qs[i]? = some c at found
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have pos : i < a.val.length := len ▸ hi
  rw [show qs[i] = (mk ⟨i,pos⟩).choose from List.getElem_ofFn hi]
  exact (mk ⟨i,pos⟩).choose_spec.2 u

end TlsAuthentication.Foundations.Signatures.Order.Observed
