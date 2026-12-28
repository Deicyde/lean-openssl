module

public import TlsAuthentication.Foundations.SignWire
public import TlsAuthentication.Foundations.SignCredit

/-!
# Independent register choices for the two signature branches

A trial can depend on all the permitted advice. Its credited wins are
exactly the successful field readings, including any success on samples
outside the targeted branch.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Registers
open Targets Targets.Recorder Composition Experiment Circuit

variable {q : Resources} {Ω S : Type} {d : Deployment Ω S}
  {plan : ServicePlan S} {en : Enrollment Ω} {a : d.Attacker} {z : Advice d}
  {flag : Bool} {ε : Rat}

@[expose] public def Branch (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (flag : Bool) : Prop :=
  ∃ t : Trial d.limits q, ∀ u, d.law.support u → advice d plan u = z →
    Credit.Need d q a flag u → t.Success (d.publicInput u)

public theorem branch_player (cost : Adequate d plan en q)
    (h : Branch d plan q a z flag) :
    ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧
      ∀ u, d.law.support u → advice d plan u = z → Credit.Need d q a flag u →
        Wins d plan p u := by
  obtain ⟨t,works⟩ := h
  exact ⟨t.player,t.eligible cost,fun u hu same hit =>
    (t.win_iff plan u).mpr (works u hu same hit)⟩

public theorem branch_of_exposed (h : Exposed d plan q (instrument actual) a z)
    (flag : Bool) : Branch d plan q a z flag := by
  obtain ⟨t,works⟩ := h
  exact ⟨t,fun u hu same hit => works u hu ⟨same,Credit.need_sub hit⟩⟩

public theorem branch_of_registers (cost : Adequate d plan en q)
    (t : Trial d.limits q)
    (ok : ∀ u, d.law.support u → advice d plan u = z → Credit.Need d q a flag u →
      let pub := initialBits (d.publicInput u)
      t.left.Aligned pub ∧ t.right.Aligned pub ∧ Verified (d.publicInput u) (t.move pub)) :
    Branch d plan q a z flag := by
  refine ⟨t,?_⟩
  intro u hu same hit
  obtain ⟨left,right,valid⟩ := ok u hu same hit
  exact (t.success_iff (input_size cost hu) left right).mpr valid

public theorem branch_of_policy (env : Conditional.Environment d plan en q)
    (t : Trial d.limits q)
    (ok : ∀ u, d.law.support u → advice d plan u = z → Credit.Need d q a flag u →
      let pub := initialBits (d.publicInput u)
      t.left.Aligned pub ∧ t.right.Aligned pub ∧
      t.move pub = policy d plan a z a.val.length
        (wire (Synthesis.tape d plan q a z a.val.length u))) :
    Branch d plan q a z flag := by
  refine ⟨t,?_⟩
  intro u hu same hit
  obtain ⟨left,right,eq⟩ := ok u hu same hit
  have reach : Cell d plan (instrument actual) q a z u := ⟨same,Credit.need_sub hit⟩
  obtain ⟨_,x,run,yes,_,last,tr,b,w,cap,_,allowed,_⟩ := hit
  have recd : Recorded d plan a z u x w := ⟨hu,same,run,yes,last,tr,b,cap⟩
  apply t.copied env.cost hu cap left right
  rw [eq,Synthesis.tape_eq _ reach run]
  exact policy_final env recd allowed

@[expose] public def strategy (cost : Adequate d plan en q)
    (trials : Advice d → Trial d.limits q) : Credit.Strategy d plan en q where
  player z := (trials z).player
  eligible z := (trials z).eligible cost
  order _ _ := unchanged _ _

@[expose] public def Seen (d : Deployment Ω S) (plan : ServicePlan S)
    (trials : Advice d → Trial d.limits q) (u : Ω) : Prop :=
  (trials (advice d plan u)).Success (d.publicInput u)

public theorem earned_iff (cost : Adequate d plan en q)
    (trials : Advice d → Trial d.limits q) (u : Ω) :
    Credit.Earned (strategy cost trials) u ↔ Seen d plan trials u :=
  (original_tape (trials (advice d plan u)).player u).trans
    ((trials (advice d plan u)).win_iff plan u)

public theorem seen_bound (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (trials : Advice d → Trial d.limits q) : d.law.probability (Seen d plan trials) ≤ ε := by
  rw [d.law.probability_congr (Q := Credit.Earned (strategy env.cost trials))
    (fun u _ => (earned_iff env.cost trials u).symm)]
  exact Credit.earned_le env game _

public theorem branch_charge (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (trials : Advice d → Trial d.limits q)
    (balance : Credit.Balanced d.law (Credit.Need d q a flag) (Seen d plan trials)) :
    d.law.probability (Credit.Need d q a flag) ≤ ε :=
  Rat.le_trans (Credit.compare _ _ _ balance) (seen_bound env game trials)

end TlsAuthentication.Foundations.Signatures.Order.Registers
