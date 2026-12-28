module

public import TlsAuthentication.Foundations.ServiceMassCount

/-!
# Distinct pairs of service coins and public enrollment inputs

The public input is determined by the independently sampled seed on
positive atoms. Its distribution can be nonuniform. The existing public
key mass bound controls the probability of each individual input.
-/
namespace TlsAuthentication.Foundations.ServiceMass
open Targets Composition Experiment Witness

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

@[expose] public def observation (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (ω : Ω) : Bytes × Circuit.Bits :=
  (serviceTape d plan ω, authorityInput d.game en.book ω)

public noncomputable def rows (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (P : Ω → Prop) :=
  hits d.law (observation d plan en) P

public theorem joint (coins : IndependentCoins d plan en) (reg : Registered d en)
    (bs : Bytes) (bits : Circuit.Bits) :
    d.law.probability (fun ω => observation d plan en ω = (bs,bits)) =
      d.law.probability (fun ω => serviceTape d plan ω = bs) *
        d.law.probability (fun ω => authorityInput d.game en.book ω = bits) := by
  simp only [observation, Prod.mk.injEq]
  refine d.law.independent_event (serviceTape d plan) en.seed
    (d.law.swap_joint _ _ (fun a b => coins.seed_service (· = a) (· = b))) _ _ ?_
  intro x y hx hy eq
  rw [reg.authorityInput_eq hx hy eq]

private theorem cell (coins : IndependentCoins d plan en) (reg : Registered d en)
    (rand : RandomizedEnrollment d en) (row : Bytes × Circuit.Bits) :
    d.law.probability (fun ω => observation d plan en ω = row) *
        (256 : Rat) ^ width plan en ≤ keyMassLimit := by
  obtain ⟨bs,bits⟩ := row
  have tape : d.law.probability (fun ω => serviceTape d plan ω = bs) *
      (256 : Rat) ^ width plan en ≤ 1 :=
    uniform_cover (tape_uniform coins) (· = bs) [bs] (by intro x _ h; exact List.mem_singleton.mpr h)
  have one := Authority.inputs_mass reg rand [bits]
  simp only [List.mem_singleton,List.length_cons,List.length_nil] at one
  change d.law.probability (fun ω => authorityInput d.game en.book ω = bits) ≤
    1 * keyMassLimit at one
  rw [Rat.one_mul] at one
  rw [joint coins reg,Rat.mul_comm (d.law.probability _) _,Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left tape (d.law.probability_bounds _).1)
    (by rw [Rat.mul_one]; exact one)

private theorem cover (coins : IndependentCoins d plan en) (reg : Registered d en)
    (rand : RandomizedEnrollment d en) (xs : List (Bytes × Circuit.Bits)) :
    d.law.probability (fun ω => observation d plan en ω ∈ xs) *
      (256 : Rat) ^ width plan en ≤ (xs.length : Rat) * keyMassLimit := by
  induction xs with
  | nil =>
    simp only [List.not_mem_nil,d.law.probability_false,Rat.zero_mul,List.length_nil]
    change 0 ≤ 0 * keyMassLimit
    rw [Rat.zero_mul]; exact Rat.le_refl
  | cons row xs ih =>
    have sub := d.law.probability_le_add
      (P := fun ω => observation d plan en ω ∈ row :: xs)
      (Q := fun ω => observation d plan en ω ∈ xs)
      (Bad := fun ω => observation d plan en ω = row)
      (fun _ _ no mem => (List.mem_cons.mp mem).resolve_left no)
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right sub
      (Rat.le_of_lt (Rat.pow_pos (by decide : (0 : Rat) < 256)))) ?_
    rw [Rat.add_mul,List.length_cons,Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl,
      Rat.add_mul,Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih)
      (Rat.add_le_add_left.mpr (cell coins reg rand row))

public theorem joint_mass (coins : IndependentCoins d plan en) (reg : Registered d en)
    (rand : RandomizedEnrollment d en) (P : Ω → Prop) :
    d.law.probability P * (256 : Rat) ^ width plan en ≤
      ((rows d plan en P).length : Rat) * keyMassLimit :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (covered d.law (observation d plan en) P)
    (Rat.le_of_lt (Rat.pow_pos (by decide : (0 : Rat) < 256))))
    (cover coins reg rand _)

end TlsAuthentication.Foundations.ServiceMass
