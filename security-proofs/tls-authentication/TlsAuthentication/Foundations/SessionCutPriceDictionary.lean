module

public import TlsAuthentication.Foundations.SessionCutPriceCases
public import TlsAuthentication.Foundations.ShareExactService
import all TlsAuthentication.Foundations.Channel
import TlsAuthentication.Witness.Dispersion

/-!
# Even dictionaries selected from independent data must be large

Fix the host grid, the enrollment seed and every byte of the service
tape outside one specified exchange interval. The remaining block is
still uniform. A large event therefore needs many distinct values of
that block for at least one fixed choice of all the retained bytes.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Witness Spec.TlsConn Spec.Tlsext Channel ShareExact

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker}
  {law : Law Ω} {aux : Ω → A} {block : Ω → Bytes} {n : Nat} {P : Ω → Prop} {ε : Rat}

/-- No bound on dictionary construction cost or advice length is needed.
The table is selected before observing its own challenge bytes. -/
public theorem large_dictionary (ind : SessionProduct.Split law aux block n)
    (high : ε < law.probability P) (dict : A → List Bytes)
    (covers : ∀ x, law.support x → P x → block x ∈ dict (aux x)) :
    ∃ z, ε * (256 : Rat)^n < ((dict z).length : Rat) := by
  apply Classical.byContradiction
  intro small
  apply Rat.not_le.mpr high
  refine law.selection_bound_of_joint aux block P (fun z x => block x ∈ dict z) ε
    covers ?_ ind.joint (by intro z x y _ _ eq; rw [eq])
  intro z
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := n) (by decide : (0:Rat) < 256))
  exact Rat.le_trans (uniform_cover ind.uniform (fun bs => bs ∈ dict z) (dict z) (fun _ _ h => h))
    (Rat.not_lt.mp (fun big => small ⟨z,big⟩))

/-- Use the duplicate-free, exact list of supported hits in each cell. -/
public theorem large_cell (ind : SessionProduct.Split law aux block n)
    (high : ε < law.probability P) :
    ∃ z, ε * (256 : Rat)^n <
      ((ServiceMass.hits law block (fun x => P x ∧ aux x = z)).length : Rat) :=
  large_dictionary ind high (fun z => ServiceMass.hits law block (fun x => P x ∧ aux x = z))
    (fun x hw hit => (ServiceMass.mem_hits _ _ _ _).mpr ⟨x,hw,rfl,hit,rfl⟩)

public theorem calibrated_cell (ind : SessionProduct.Split law aux block n)
    (high : Calibration.errors.generator < law.probability P) (enough : 64 ≤ 8 * n) :
    ∃ z, 2 ^ (8 * n - 64) <
      (ServiceMass.hits law block (fun x => P x ∧ aux x = z)).length := by
  obtain ⟨z,lower⟩ := large_cell ind high
  refine ⟨z,?_⟩
  have h := Rat.mul_lt_mul_of_pos_right lower (by decide +kernel : (0:Rat) < 2^64)
  rw [Rat.mul_comm Calibration.errors.generator, Rat.mul_assoc,
    show Calibration.errors.generator * 2^64 = 1 by decide +kernel, Rat.mul_one] at h
  apply Nat.lt_of_mul_lt_mul_right (a := 2^64)
  rw [← Nat.pow_add,Nat.sub_add_cancel enough,Nat.pow_mul,show (2:Nat)^8 = 256 by rfl]
  apply Rat.natCast_lt_natCast.mp
  rw [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_pow]
  exact h

/-- For any fixed service slot, a single advice value must leave more
than 2^192 plain or 2^448 hybrid exchange blocks on the supported event.
The value of that advice may differ between slots or groups. -/
public theorem slot_variation (coins : IndependentCoins d plan en)
    (high : Calibration.errors.generator < d.law.probability P)
    {i : Nat} (lt : i < plan.slots) (group : NamedGroup) :
    ∃ z, 2 ^ (8 * serverWidth group - 64) <
      (ServiceMass.hits d.law (serverCoins d i group)
        (fun x => P x ∧ serviceOutside d plan en i group x = z)).length :=
  calibrated_cell (server_split coins lt group) high (by unfold serverWidth; split <;> decide)

end TlsAuthentication.Foundations.Origins.SessionCut
