module

public import TlsAuthentication.Foundations.OriginsSession

/-! # Charging the two supported exchange failures once per slot and share -/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Composition

/-- The ideal replay union uses two failure tests per slot and share.
The distinguishing component remains available at the original multiplicity. -/
public theorem charge {e : Advantages} {fail dist : Rat} (nn : 0 ≤ fail)
    (le : fail + dist ≤ e.exchange) (slots shares tests : Nat) :
    sessionCost {e with exchange := dist} slots shares tests +
      (slots : Rat) * (((shares + 1 : Nat) : Rat) * (fail + fail)) ≤
      sessionCost e slots shares tests := by
  let m : Rat := (shares + 1 : Nat)
  let c : Rat := 12 * (slots : Rat) * m
  have pos : 0 ≤ c := Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    Rat.natCast_nonneg
  have small : fail + fail ≤ 12 * fail := by
    have h := Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (1 : Rat) + 1 ≤ 12) nn
    rwa [Rat.add_mul, Rat.one_mul] at h
  have cover : (slots : Rat) * (m * (fail + fail)) ≤ c * fail := by
    unfold c
    rw [← Rat.mul_assoc, Rat.mul_assoc 12, Rat.mul_comm 12, Rat.mul_assoc _ 12]
    exact Rat.mul_le_mul_of_nonneg_left small (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  let tail := (2 * (tests : Rat)) * (e.finished + e.record)
  let head := e.generator + 2 * e.hash
  change head + c * (dist + e.schedule + tail) + _ ≤ head + c * (e.exchange + e.schedule + tail)
  rw [Rat.add_assoc head]
  refine Rat.add_le_add_left.mpr (Rat.le_trans (Rat.add_le_add_left.mpr cover) ?_)
  rw [← Rat.mul_add, Rat.add_comm _ fail, ← Rat.add_assoc, ← Rat.add_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr le)) pos

end TlsAuthentication.Foundations.Origins.ShareCases
