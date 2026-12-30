module

public import TlsAuthentication.Foundations.SignObsReduction
import all TlsAuthentication.Foundations.SignObsMass
import all TlsAuthentication.Foundations.SignBitsProgram
import all TlsAuthentication.Foundations.SignSynthesis

/-!
# Charging the actual query and terminal circuits

A single bound covers every query instruction. The final answer
has its own size limit. The adaptive transcript and enrollment
projection use the same simulation as the observed signing player.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Experiment Targets.Recorder
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {ε : Rat}

public theorem measured_player (_env : Conditional.Environment d plan en q)
    {k l : Nat} (bill : d.limits.rounds * k + l ≤ q.work)
    (asks : ∀ i, i < a.val.length → Asked row i k)
    (last : Answered row l) :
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
  · have total := BitsTest.sumBound qs k (by
      intro op h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact (mk i).choose_spec.1)
    rw [len] at total
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans total
      (Nat.mul_le_mul_right _ a.property.1)) fee) bill
  intro u i c found
  change qs[i]? = some c at found
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have pos : i < a.val.length := len ▸ hi
  rw [show qs[i] = (mk ⟨i,pos⟩).choose from List.getElem_ofFn hi]
  exact (mk ⟨i,pos⟩).choose_spec.2 u

public theorem measured_mass (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    {k l : Nat} (bill : d.limits.rounds * k + l ≤ q.work)
    (asks : ∀ i, i < a.val.length → Asked row i k)
    (last : Answered row l) :
    d.law.probability (BitsTest.Projects en row) ≤ ε := by
  obtain ⟨p,cost,shape,ask,answer⟩ := measured_player env bill asks last
  let perm := fun seed => scheduledOrder plan.slots en.signWidth (order d plan en a z seed)
  have bound := Credit.cell_earned_le env game p cost perm
  have h := d.law.probability_le_add (P := BitsTest.Projects en row)
    (Q := Credit.CellEarned d plan en p perm) (Bad := fun _ => False) (by
      rintro ω hw _ ⟨u,seed,tapes⟩
      have win := earns env p shape (row u) (ask u) (answer u)
      unfold Credit.CellEarned at win ⊢
      rw [← seed,← tapes]
      exact (with_tape_eq env.registry p _ (row u).property.1 hw seed).mp win)
  rw [d.law.probability_false,Rat.add_zero] at h
  exact Rat.le_trans h bound

open BitsTest (Branch liftRow Minimal)

/-- It suffices to compile a player on each minimal family returned
by the conflict reduction. The two size limits may vary by family. -/
public theorem measured_need (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (a : d.Attacker) (flag : Bool)
    (compiled : ∀ (z : Advice d) (xs : List (Branch d plan q a z flag)),
      Credit.CellExcess d plan en q ε a z flag → Minimal en ε xs → Hard (liftRow ∘ xs.get) →
      ∃ k l, d.limits.rounds * k + l ≤ q.work ∧
        (∀ i, i < a.val.length → Asked (liftRow ∘ xs.get) i k) ∧
        Answered (liftRow ∘ xs.get) l) :
    d.law.probability (Credit.Need d q a flag) ≤ ε := by
  rcases need_or_conflict env game a flag with le | ⟨z,xs,cell,small,hard⟩
  · exact le
  obtain ⟨_,_,bill,asks,last⟩ := compiled z xs cell small hard
  exact (Rat.not_le.mpr small.1 (measured_mass env game bill asks last)).elim

end TlsAuthentication.Foundations.Signatures.Order.Observed
