module

public import TlsAuthentication.Foundations.AuthoritySubsetLists
import all TlsAuthentication.Foundations.AuthoritySubsetLists

/-!
# A sufficient 43-wire condition at the example calibration

At most 29 wire values select a row and at most 14 more can be
enumerated in the existing union bound. This statement only concerns
which supported samples share a witnessed certificate. It does not
assume that the computation producing a certificate uses few gates.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

/-- Each successful sample must have at least one edge whose raw
certificate is the chosen function of the specified input positions. -/
@[expose] public def SharedCandidate (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (indices : List Nat) : Prop :=
  ∃ f : Circuit.Bits → Bytes, ∀ ω, d.law.support ω →
    ∀ i body, EdgeRow d plan en q a z i ω body →
      ∃ j y, EdgeRow d plan en q a z j ω y ∧ candidateAt y j = f (batchView d en indices ω)

/-- Replace the last fourteen (or fewer) coordinates by a fixed list
of possible raw answers for each of the remaining coordinate values. -/
public theorem SharedCandidate.lists {a : d.Attacker} {z : Advice d} {indices : List Nat}
    {k : Nat} (shared : SharedCandidate d plan en q a z indices)
    (small : indices.length ≤ k + 14) :
    ProjectedLists d plan en q a z (indices.take k) := by
  obtain ⟨f,hit⟩ := shared
  let tail := indices.drop k
  refine ⟨fun key => (words tail.length).map (fun rest => f (key ++ rest)),?_,?_⟩
  · intro key
    rw [List.length_map,words_length]
    have short : tail.length ≤ 14 := by rw [show tail = indices.drop k from rfl,List.length_drop]; omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) short
  · intro ω hw i body edge
    obtain ⟨j,y,good,eq⟩ := hit ω hw i body edge
    refine ⟨j,y,good,List.mem_map.mpr ⟨batchView d en tail ω,mem_words (List.length_map _),?_⟩⟩
    rw [eq]
    unfold batchView tail
    rw [← List.map_append,List.take_append_drop]

public theorem calibrated_wires (env : Conditional.Environment d plan en Calibration.resources)
    (ca : AuthorityIntegrity d.game en.book (Calibration.resources.limits 0) e.authority)
    (share : ∀ a z, ∃ indices : List Nat, (∀ i ∈ indices, i < Calibration.resources.endpoint) ∧
      indices.length ≤ 43 ∧ SharedCandidate d plan en Calibration.resources a z indices)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan Calibration.resources e) := by
  refine calibrated_projected env ca ?_ v r hr
  intro a z
  obtain ⟨indices,bounded,short,works⟩ := share a z
  exact ⟨indices.take 29,fun i hi => bounded i (List.mem_of_mem_take hi),
    by rw [List.length_take]; exact Nat.min_le_left _ _,works.lists short⟩

/-- A subset of *unprojected* rows admitted by the previous sparse cost
estimate is already below a single calibrated charge, by key mass alone.
This comparison uses no CA assumption and makes no lower-bound claim
about other circuits. -/
public theorem calibrated_sparse_subset (env : Conditional.Environment d plan en Calibration.resources)
    {B : Ω → Prop}
    (fits : sparseCost Calibration.resources
      (batchKeys d.law (authorityInput d.game en.book) B).length ≤ Calibration.resources.work) :
    d.law.probability (fun ω => authorityInput d.game en.book ω ∈
      batchKeys d.law (authorityInput d.game en.book) B) < Calibration.errors.authority := by
  let keys := batchKeys d.law (authorityInput d.game en.book) B
  have count : keys.length ≤ 10948699 := by
    apply Nat.le_of_not_lt
    intro large
    have over := Nat.le_trans (sparseCost_mono (show 10948700 ≤ keys.length from large)) fits
    exact Nat.not_lt_of_ge over sparse_threshold.2
  have mass := Rat.le_trans (inputs_mass env.registry env.enrollment keys)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
      (show 0 ≤ keyMassLimit by decide +kernel))
  apply Rat.not_le.mp
  intro high
  exact (by decide +kernel :
    ¬ Calibration.errors.authority ≤ ((10948699 : Nat) : Rat) * keyMassLimit)
    (Rat.le_trans high mass)

end TlsAuthentication.Foundations.Authority
