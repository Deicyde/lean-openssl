module

public import TlsAuthentication.Foundations.SignExactCost
import all TlsAuthentication.Foundations.SignatureZero
import all TlsAuthentication.Foundations.SignSynthesisRound

/-!
# Eliminating all constant terminal cells

If one terminal packet serves the reachable feeds, a literal containing the
checked tuple suffices, even when the query rounds vary with the input.
Every numerical bound here follows from the existing deployment costs.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Synthesis
open Targets Targets.Recorder Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d} {ε : Rat}

private theorem accepted (env : Conditional.Environment d plan en q) {m : Oracle.Move}
    (fixed : Fixed (keys d plan q a z a.val.length)
      (fun b => policy d plan a z a.val.length (wire b)) m)
    (ω : Ω) (hw : d.law.support ω) (hit : Cell d plan (instrument actual) q a z ω) :
    m.left.length ≤ 2^16 ∧ m.right.length ≤ 2^16 ∧
    Wins d plan (Oracle.CopyMove.player q.endpoint m) ω := by
  have row : tape d plan q a z a.val.length ω ∈ keys d plan q a z a.val.length :=
    (Oracle.Packed.mem_keys _ _ _).mpr ⟨ω,hw,rfl,hit⟩
  have eq := fixed.2 _ row
  have reach := hit
  obtain ⟨adv,_,x,run,yes,_,last,t,b,w,cap,allowed,_⟩ := hit
  have recd : Recorded d plan a z ω x w := ⟨hw,adv,run,yes,last,t,b,cap⟩
  have terminal := policy_final env recd allowed
  rw [tape_eq a.val.length reach run] at eq
  dsimp only at eq
  rw [eq] at terminal
  obtain ⟨tag,idx,_,left,right,entry,alg,lookup,_,scheme,verified⟩ := copies_verified cap terminal
  have lt := Nat.lt_of_lt_of_le idx (directory_length env.cost hw)
  refine ⟨Nat.le_of_lt left,Nat.le_of_lt right,?_⟩
  unfold Wins Win
  rw [Oracle.CopyMove.run q.endpoint m tag (Nat.lt_trans lt Nat.lt_two_pow_self)]
  exact ⟨entry,alg,lookup,scheme,List.not_mem_nil,List.not_mem_nil,verified⟩

public theorem terminal_literal (env : Conditional.Environment d plan en q)
    (constant : ConstantAt d plan q a z a.val.length) :
    ∃ m, Oracle.Eligible (q.limits d.limits.rounds) (Oracle.CopyMove.player q.endpoint m) ∧
      ∀ ω, d.law.support ω → Cell d plan (instrument actual) q a z ω →
        Wins d plan (Oracle.CopyMove.player q.endpoint m) ω := by
  obtain ⟨m,fixed⟩ := constant
  by_cases live : ∃ ω, d.law.support ω ∧ Cell d plan (instrument actual) q a z ω
  · obtain ⟨ω,hw,hit⟩ := live
    obtain ⟨left,right,_⟩ := accepted env fixed ω hw hit
    exact ⟨m,Oracle.CopyMove.eligible _ _ left right (copy_price env),
      fun u hu yes => (accepted env fixed u hu yes).2.2⟩
  exact ⟨⟨0,0,[],[]⟩,Oracle.CopyMove.eligible _ _ (by decide) (by decide) (copy_price env),
    fun u hu yes => (live ⟨u,hu,yes⟩).elim⟩

public theorem literal_covers (env : Conditional.Environment d plan en q)
    (constant : ConstantAt d plan q a z a.val.length) :
    Covers d plan en q (instrument actual) a z := by
  obtain ⟨m,eligible,win⟩ := terminal_literal env constant
  exact covers_same ⟨_,eligible,win⟩

public theorem calibrated_dichotomy (env : Conditional.Environment d plan en Calibration.resources)
    (mass : Calibration.errors.signature <
      ((Signatures.rows d plan (instrument actual) Calibration.resources a z).length : Rat) *
        keyMassLimit) :
    (∃ m, Oracle.Eligible (Calibration.resources.limits d.limits.rounds)
      (Oracle.CopyMove.player Calibration.resources.endpoint m) ∧
      ∀ ω, d.law.support ω → Cell d plan (instrument actual) Calibration.resources a z ω →
        Wins d plan (Oracle.CopyMove.player Calibration.resources.endpoint m) ω) ∨
    Calibration.resources.work < work d plan Calibration.resources a z := by
  by_cases same : ConstantAt d plan Calibration.resources a z a.val.length
  · exact .inl (terminal_literal env same)
  exact .inr (calibrated_over_budget env mass (Nat.le_refl _) same)

end TlsAuthentication.Foundations.Signatures.Order.Synthesis
