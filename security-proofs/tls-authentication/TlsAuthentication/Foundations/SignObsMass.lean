module

public import TlsAuthentication.Foundations.SignObsPlayer
public import TlsAuthentication.Foundations.SignBitsMass
public import TlsAuthentication.Foundations.SignSourcePlay
import all TlsAuthentication.Foundations.SignSynthesis

/-!
# Charging a family of executions with directory aliases

The player sees only the public input and the chronological replies.
Replay first establishes success on every chosen representative.
Equality of enrollment seeds and signing tapes then transfers success
to the projection measured by the original signing game.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Targets.Recorder
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base : Nat}
  {row : A → Supported d plan q a z} {ε : Rat}

private theorem earns (env : Conditional.Environment d plan en q)
    (p : Oracle.Player) (shape : p.queries.length = a.val.length)
    (u : Supported d plan q a z)
    (ask : ∀ i c, p.queries[i]? = some c → Source.Same (d.publicInput u.val)
      (Oracle.eval c (live i u)) (needed i u))
    (answer :
      let out := Oracle.eval p.final (live a.val.length u)
      let goal := needed a.val.length u
      out.tag = goal.tag ∧ Source.keyAt (d.publicInput u.val) out.index =
        Source.keyAt (d.publicInput u.val) goal.index ∧ out.left = goal.left ∧
        out.right = goal.right) :
    Credit.CellEarned d plan en p
      (fun seed => scheduledOrder _ _ (order d plan en a z seed)) u.val := by
  obtain ⟨ω,hw,hit⟩ := u
  obtain ⟨x,run,yes,fresh,last,t,b,w,cap,allowed,new⟩ := hit.2.2
  have recorded : Recorded d plan a z ω x w := ⟨hw,hit.1,run,yes,last,t,b,cap⟩
  have valid := actual_valid env hw hit.1 run yes
  have chronological := pad valid (a.val.length - (actualRows d plan a ω x).length)
  have len := shape.trans (calls_length (plan := plan) a ω x).symm
  have agree (i : Nat) (c : Oracle.Instruction) (found : p.queries[i]? = some c) :
      Source.Same (d.publicInput ω) (Oracle.eval c (feed d plan a ω x i))
        (target d plan a ω x w i) := by
    have h := ask i c found
    rw [needed,live,Synthesis.tape_eq _ hit run,policy_eq env recorded] at h
    exact h
  have dialogue := Source.replay (m := terminal (d.publicInput ω) w)
    (past := initialBits (d.publicInput ω)) chronological len agree
  rw [shape] at dialogue
  dsimp only at answer
  rw [needed,live,Synthesis.tape_eq _ hit run] at answer
  obtain ⟨tag,key,left,right⟩ := answer
  exact dialogue_win env hw cap fresh allowed new dialogue
    (Source.copies_alias (policy_final env recorded allowed) tag key left right)

public theorem mass (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (cap : Funded d.limits q depth base)
    (asks : ∀ i, i < a.val.length → Asked row i (askBill q.endpoint depth base))
    (last : Answered row (lastBill q.endpoint depth base)) :
    d.law.probability (BitsTest.Projects en row) ≤ ε := by
  obtain ⟨p,cost,shape,ask,answer⟩ := player env cap asks last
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

end TlsAuthentication.Foundations.Signatures.Order.Observed
