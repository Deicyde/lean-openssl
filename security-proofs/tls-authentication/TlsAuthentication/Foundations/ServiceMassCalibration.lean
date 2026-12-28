module

public import TlsAuthentication.Foundations.ServiceMassPublic
public import TlsAuthentication.Foundations.OriginsSession
public import TlsAuthentication.Calibration

/-!
# Necessary support sizes at the calibrated primitive error

Write N for the number of bytes in the service tape. At probability
strictly above 2⁻⁶⁴, an event must meet more than 2^(8N−64) service
tapes when there is a slot. Its pairs of tapes and enrollment inputs
number more than 2^(8N+64), including when no slot exists.
-/
namespace TlsAuthentication.Foundations.ServiceMass
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {P : Ω → Prop}

private theorem scale {p bound : Rat} {k : Nat}
    (high : Calibration.errors.generator < p) (le : p * (256 : Rat)^k ≤ bound) :
    (1 / 2^64 : Rat) * (256 : Rat)^k < bound := by
  have strict := Rat.mul_lt_mul_of_pos_right high (Rat.pow_pos (n := k) (by decide : (0:Rat) < 256))
  exact Rat.not_le.mp (fun h => Rat.not_le.mpr strict (Rat.le_trans le h))

/-- This form remains correct at zero slots, where the sole possible
service tape is the empty byte string. -/
public theorem calibrated_count (coins : IndependentCoins d plan en)
    (high : Calibration.errors.generator < d.law.probability P) :
    2 ^ (8 * width plan en) < (tapes d plan P).length * 2^64 := by
  have h := Rat.mul_lt_mul_of_pos_right (scale high (mass coins P))
    (by decide +kernel : (0:Rat) < 2^64)
  rw [Rat.mul_comm (1 / 2^64), Rat.mul_assoc,
    Rat.div_mul_cancel (by decide +kernel : (2:Rat)^64 ≠ 0), Rat.mul_one] at h
  rw [Nat.pow_mul,show (2:Nat)^8 = 256 from rfl]
  apply Rat.natCast_lt_natCast.mp
  rw [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_pow]
  exact h

public theorem calibrated_tapes (coins : IndependentCoins d plan en)
    (positive : 0 < plan.slots) (high : Calibration.errors.generator < d.law.probability P) :
    2 ^ (8 * width plan en - 64) < (tapes d plan P).length := by
  have w : 96 + en.signWidth ≤ width plan en := Nat.le_mul_of_pos_left _ positive
  apply Nat.lt_of_mul_lt_mul_right (a := 2^64)
  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : 64 ≤ 8 * width plan en)]
  exact calibrated_count coins high

public theorem calibrated_rows (coins : IndependentCoins d plan en) (reg : Registered d en)
    (rand : RandomizedEnrollment d en) (high : Calibration.errors.generator < d.law.probability P) :
    2 ^ (8 * width plan en + 64) < (rows d plan en P).length := by
  have h := Rat.mul_lt_mul_of_pos_right (scale high (joint_mass coins reg rand P))
    (by decide +kernel : (0:Rat) < 2^128)
  rw [Rat.mul_comm (1 / 2^64),Rat.mul_assoc, Rat.mul_assoc _ keyMassLimit,
    show (1 / 2^64 : Rat) * 2^128 = 2^64 by decide +kernel,
    show keyMassLimit * 2^128 = 1 by decide +kernel,Rat.mul_one] at h
  rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^8 = 256 from rfl]
  apply Rat.natCast_lt_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow]
  exact h

/-- The lower bounds apply to any over-budget event at the calibrated
resources, even if the event was selected using the full sample. -/
public theorem calibrated (env : Conditional.Environment d plan en Calibration.resources)
    {fee : Rat} (minimum : Calibration.errors.generator ≤ fee)
    (high : fee < d.law.probability P) :
    (0 < plan.slots → 2 ^ (8 * width plan en - 64) < (tapes d plan P).length) ∧
      2 ^ (8 * width plan en + 64) < (rows d plan en P).length := by
  have strict : Calibration.errors.generator < d.law.probability P :=
    Rat.not_le.mp (fun h => Rat.not_le.mpr high (Rat.le_trans h minimum))
  exact ⟨fun positive => calibrated_tapes env.coins positive strict,
    calibrated_rows env.coins env.registry env.enrollment strict⟩

private theorem first {a b : Rat} (pos : 0 ≤ b) : a ≤ a + b := by
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := a)).mpr pos

public theorem session_minimum (slots tests : Nat) :
    Calibration.errors.generator ≤ Origins.sessionCost Calibration.errors slots
      Calibration.resources.shares tests := by
  unfold Origins.sessionCost
  exact Rat.le_trans (first (by decide +kernel))
    (first (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
      (Rat.add_nonneg (by decide +kernel)
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by decide +kernel)))))

public theorem session (env : Conditional.Environment d plan en Calibration.resources)
    (high : Origins.sessionCost Calibration.errors plan.slots Calibration.resources.shares
      (attempts d.limits) < d.law.probability P) :
    (0 < plan.slots → 2 ^ (8 * width plan en - 64) < (tapes d plan P).length) ∧
      2 ^ (8 * width plan en + 64) < (rows d plan en P).length :=
  calibrated env (session_minimum _ _) high

end TlsAuthentication.Foundations.ServiceMass
