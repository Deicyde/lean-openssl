module

public import TlsAuthentication.Foundations.SignLinearPlayer
import all TlsAuthentication.Foundations.SignLinearCompile
import all TlsAuthentication.Foundations.Lookup

/-!
# A uniform syntax bound

Only the address width contributes a logarithmic factor to the encoded
description length. The calibration check applies to all network programs
and all positions, independently of their depth, fan-out and byte values.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Circuit Authority

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {width i : Nat} {r : Round} {rs : Program}

public theorem network (round : rs[i]? = some r) :
    gatesNeeded (rs.take i) r ≤ 4*size rs := by
  have line := linear (rs.take i) r
  have cur := round_fee r
  obtain ⟨pos,rfl⟩ := List.getElem?_eq_some_iff.mp round
  have eq := congrArg size (List.take_append_drop (i+1) rs)
  rw [List.take_succ_eq_append_getElem pos] at eq
  simp only [size,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil] at eq
  unfold size at line ⊢
  omega

@[expose] public def ceiling (work endpoint : Nat) :=
  let n := 4*work
  Lookup.addressCost (2*(n+1)) (endpoint+1+n) + Lookup.addressCost 3 (n+2) +
    Lookup.addressCost (endpoint.log2+1) (endpoint+2+n) + 32

public theorem envelope {work : Nat} (limit : size rs ≤ work) (round : rs[i]? = some r)
    (span : width ≤ q.endpoint) :
    charge q width (rs.take i) r ≤ ceiling work q.endpoint := by
  have gate := Nat.le_trans (network round) (Nat.mul_le_mul_left 4 limit)
  unfold charge ceiling
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Lookup.addressCost_mono (by omega) (by omega))
      (Lookup.addressCost_mono (Nat.le_refl _) (by omega)))
    (Lookup.addressCost_mono (Nat.min_le_left _ _) (by omega))) (Nat.le_refl _)

public theorem calibrated :
    ceiling Calibration.network.work Calibration.resources.endpoint ≤ 2^34 ∧
    2^34 ≤ 6*Calibration.resources.endpoint := by
  decide +kernel

public theorem calibrated_all (limit : Circuit.Eligible Calibration.network rs)
    (round : rs[i]? = some r) (span : width ≤ Calibration.resources.endpoint) :
    charge Calibration.resources width (rs.take i) r ≤ 2^34 :=
  Nat.le_trans (envelope limit.2 round span) calibrated.1

/-- Restricting a formal width bound to the range of actual public inputs
also takes care of an empty cell. -/
public theorem Family.clip (h : Family d plan q a z i r width)
    (cost : Adequate d plan en q) : Family d plan q a z i r (min width q.endpoint) := by
  refine ⟨?_,h.visited,h.widths⟩
  intro u
  rw [← h.span u,startBits,Nat.min_eq_left (Registers.input_size cost u.property.1)]

public theorem affordable (cost : Adequate d plan en q)
    (round : a.val[i]? = some r)
    (numeric : ceiling d.limits.work q.endpoint ≤ 6*q.endpoint) (width : Nat) :
    Fits q a.val i (charge q (min width q.endpoint) (a.val.take i) r) := by
  apply fits cost a (List.getElem?_eq_some_iff.mp round).choose
  exact Nat.le_trans (envelope a.property.2 round (Nat.min_le_right _ _)) numeric

end TlsAuthentication.Foundations.Signatures.Order.Linear
