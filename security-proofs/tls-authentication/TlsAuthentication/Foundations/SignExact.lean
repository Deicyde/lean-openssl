module

public import TlsAuthentication.Foundations.SignExactMass
public import TlsAuthentication.Foundations.HelloAgree

/-!
# What remains for the original signature theorem

All hypotheses here are the original ones. If the bound is not already
established, isolate a single advice cell with genuine excess probability
on the supported enrollment and signing coins. This excludes the small
mass, fixed terminal, finite-table and general compiled-policy branches.
It is a necessary condition for an exception, not a construction of one.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Synthesis
open Targets Targets.Recorder Composition Experiment Circuit Authority
open Spec.TlsConn (VerifiedImplementation)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {e : Advantages} {ε : Rat} {r : Recorder}

public structure Excess (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (ε : Rat) (a : d.Attacker) (z : Advice d) : Prop where
  positive : 0 < ε
  nontrivial : ε < 1
  supported : ε < d.law.probability (demand d plan en q (instrument actual) a z)
  rows : ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit
  staticCost : q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length
  adaptiveCost : q.work < work d plan q a z
  varying : ¬ ConstantAt d plan q a z a.val.length
  noCompiler : ¬ Compiled d plan q a z
  noPlayer : ¬ Covers d plan en q (instrument actual) a z

public theorem required_or_excess (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (a : d.Attacker) :
    d.law.probability (Required d (instrument actual) q a) ≤ ε ∨
      ∃ z, Excess d plan en q ε a z := by
  by_cases small : ε < 1
  · by_cases pos : 0 < ε
    · by_cases existsCell : ∃ z, Excess d plan en q ε a z
      · exact .inr existsCell
      left
      apply average env.coins
      intro z
      rcases paid_or_large env game a z with low | ⟨mass,rows,one,two,vary,no,fail⟩
      · exact low
      exact (existsCell ⟨z,pos,small,mass,rows,one,two,vary,no,fail⟩).elim
    exact .inl (required_bound env game (fun positive => (pos positive).elim) a)
  exact .inl (Rat.le_trans (d.law.probability_bounds _).2 (Rat.not_lt.mp small))

public theorem signature_or_excess (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (v : VerifiedImplementation d.address) (rec : Recording d r) :
    d.game.SignatureBound r (budget d v plan q e) ∨
      ∃ a z, Excess d plan en q e.signature a z := by
  by_cases large : ∃ a z, Excess d plan en q e.signature a z
  · exact .inr large
  left
  apply Signatures.transfer secret_agreement env.clock env.framing rec
  intro a
  have required := (required_or_excess env game a).resolve_right (fun h => large ⟨a,h⟩)
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr required)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  rintro _ _ within ⟨x,done,yes,fresh,last,t,b,w,cap,_,grant,new⟩
  exact ⟨within,x,done,yes,fresh,last,t,b,w,cap,grant,new⟩

/-- A genuine excess would force different terminal actions on two
actual supported runs. Both runs use the same fixed program and advice. -/
public theorem Excess.different (h : Excess d plan en q ε a z)
    (env : Conditional.Environment d plan en q) :
    ∃ u v, d.law.support u ∧ d.law.support v ∧
      Cell d plan (instrument actual) q a z u ∧ Cell d plan (instrument actual) q a z v ∧
      policy d plan a z a.val.length (wire (tape d plan q a z a.val.length u)) ≠
        policy d plan a z a.val.length (wire (tape d plan q a z a.val.length v)) := by
  let act := fun ω => policy d plan a z a.val.length (wire (tape d plan q a z a.val.length ω))
  by_cases live : ∃ u, d.law.support u ∧ Cell d plan (instrument actual) q a z u
  · obtain ⟨u,hu,one⟩ := live
    have tag : (act u).tag < 8 := by
      obtain ⟨x,run,_⟩ := one.2.2
      unfold act
      rw [tape_eq a.val.length one run]
      exact (policy_packable env hu one run _).1
    apply Classical.byContradiction
    intro no
    apply h.varying
    refine ⟨act u,tag,?_⟩
    intro b mem
    obtain ⟨v,hv,rfl,two⟩ := (Oracle.Packed.mem_keys _ _ _).mp mem
    exact Classical.byContradiction (fun ne => no ⟨v,u,hv,hu,two,one,ne⟩)
  apply False.elim
  apply h.varying
  refine ⟨⟨0,0,[],[]⟩,(by decide : 0 < 8),?_⟩
  intro b mem
  obtain ⟨u,hu,_,one⟩ := (Oracle.Packed.mem_keys _ _ _).mp mem
  exact (live ⟨u,hu,one⟩).elim

public theorem Excess.calibrated_rows
    (h : Excess d plan en Calibration.resources Calibration.errors.signature a z) :
    2^64 < (Signatures.rows d plan (instrument actual) Calibration.resources a z).length := by
  apply Nat.lt_of_not_ge
  intro bound
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bound)
    (by decide +kernel : 0 ≤ keyMassLimit)
  exact Rat.not_lt.mpr (Rat.le_trans le (by decide +kernel :
    ((2^64 : Nat) : Rat) * keyMassLimit ≤ Calibration.errors.signature)) h.rows

/-- No eligible player may use a full-feed table in any adaptive
round of such a cell, even before the terminal action. -/
public theorem Excess.calibrated_ineligible
    (h : Excess d plan en Calibration.resources Calibration.errors.signature a z)
    (reg : Registered d en) (i : Nat)
    {indices : List Nat} {out k : Nat} {row : Bits → Lookup.Row}
    {p : Oracle.Player} {op : Oracle.Instruction} (mem : op ∈ p.queries ++ [p.final])
    (uses : let rs := (keys d plan Calibration.resources a z i).map row
            let r := Oracle.Packed.round k (Lookup.project indices out rs)
            op.first = r ∨ op.second = r) :
    ¬ Oracle.Eligible (Calibration.resources.limits d.limits.rounds) p :=
  ineligible reg (by decide +kernel) h.rows (keys_represent _ _ _ _ _ i) mem uses

end TlsAuthentication.Foundations.Signatures.Order.Synthesis
