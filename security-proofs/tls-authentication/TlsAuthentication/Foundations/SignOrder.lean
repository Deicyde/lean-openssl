module

public import TlsAuthentication.Foundations.SignOrderMass

/-!
# Reindexing the actual signing-game distribution

Allow a different reordering for each seed and advice. It may depend on
the tape values themselves provided that the map on complete block lists
is injective and preserves dimensions. The result is equality for every
event on all three components with the original sampler unchanged.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition

variable {Ω S α : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

private theorem pointwise_le {law : Law Ω} {f g : Ω → α}
    (each : ∀ v, law.probability (fun ω => f ω = v) ≤ law.probability (fun ω => g ω = v))
    (P : α → Prop) :
    law.probability (fun ω => P (f ω)) ≤ law.probability (fun ω => P (g ω)) := by
  have covered : ∀ ω, law.support ω → P (f ω) → f ω ∈ law.weights.map (fun x => f x.1) := by
    rintro ω ⟨n, mem, _⟩ _
    exact List.mem_map.mpr ⟨(ω,n), mem, rfl⟩
  generalize law.weights.map (fun x => f x.1) = xs at covered
  induction xs generalizing P with
  | nil =>
    rw [law.probability_of_disjoint_support _ (fun ω hw hp =>
      List.not_mem_nil (covered ω hw hp))]
    exact (law.probability_bounds _).1
  | cons v xs ih =>
    have head : law.probability (fun ω => f ω = v ∧ P (f ω)) ≤
        law.probability (fun ω => g ω = v ∧ P (g ω)) := by
      have restrict (s : Ω → α) :
          law.probability (fun ω => s ω = v ∧ P (s ω)) =
          law.probability (fun ω => s ω = v ∧ P v) := by
        apply law.probability_congr
        intro ω _
        exact ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, h.1.symm ▸ h.2⟩⟩
      rw [restrict f, restrict g]
      by_cases yes : P v
      · simpa only [yes, and_true] using each v
      · simp only [yes, and_false, Rat.le_refl]
    have tail := ih (fun a => a ≠ v ∧ P a) (by
      intro ω hw h
      exact (List.mem_cons.mp (covered ω hw h.2)).resolve_left h.1)
    rw [law.probability_split (fun ω => P (f ω)) (fun ω => f ω = v),
      law.probability_split (fun ω => P (g ω)) (fun ω => g ω = v)]
    exact Rat.le_trans (Rat.add_le_add_right.mpr head) (Rat.add_le_add_left.mpr tail)

private theorem pointwise_eq {law : Law Ω} {f g : Ω → α}
    (each : ∀ v, law.probability (fun ω => f ω = v) ≤ law.probability (fun ω => g ω = v))
    (P : α → Prop) :
    law.probability (fun ω => P (f ω)) = law.probability (fun ω => P (g ω)) := by
  apply Rat.le_antisymm (pointwise_le each P)
  have opposite := pointwise_le each (fun a => ¬ P a)
  have total := (law.probability_split (fun _ => True) (fun ω => P (g ω))).symm.trans
    (law.probability_split (fun _ => True) (fun ω => P (f ω)))
  simp only [and_true] at total
  have le : law.probability (fun ω => P (g ω)) + law.probability (fun ω => ¬ P (g ω)) ≤
      law.probability (fun ω => P (f ω)) + law.probability (fun ω => ¬ P (g ω)) := by
    rw [total]
    exact Rat.add_le_add_left.mpr opposite
  exact Rat.add_le_add_right.mp le

/-- A reindexing chosen from the seed and advice need not be constant
across the experiment. Injectivity is used only within a fixed cell. -/
public theorem reorder (coins : IndependentCoins d plan en)
    (order : Advice d → Bytes → Reindex plan.slots en.signWidth)
    (P : Advice d → Bytes → List Bytes → Prop) :
    d.law.probability (fun ω => P (advice d plan ω) (en.seed ω)
      ((order (advice d plan ω) (en.seed ω)).apply (signingTapes d plan ω))) =
      d.law.probability (fun ω => P (advice d plan ω) (en.seed ω) (signingTapes d plan ω)) := by
  let move := fun z : Advice d × Bytes × List Bytes =>
    (z.1, z.2.1, (order z.1 z.2.1).apply z.2.2)
  let orig := signingCell d plan en
  refine pointwise_eq (f := fun ω => move (orig ω)) (g := orig) ?_
    (fun z => P z.1 z.2.1 z.2.2)
  intro z
  by_cases has : ∃ u, d.law.support u ∧ move (orig u) = z
  · obtain ⟨u, hu, rfl⟩ := has
    have valid := signing_blocks coins u hu
    have eq : d.law.probability (fun ω => move (orig ω) = move (orig u)) =
        d.law.probability (fun ω => orig ω = orig u) := by
      apply d.law.probability_congr
      intro ω hw
      refine ⟨?_, congrArg move⟩
      simp only [move, orig, signingCell, Prod.mk.injEq]
      rintro ⟨ad, seed, changed⟩
      rw [ad, seed] at changed
      exact ⟨ad, seed, (order _ _).injective _ _ (signing_blocks coins ω hw) valid changed⟩
    have equal : d.law.probability (fun ω => orig ω = orig u) =
        d.law.probability (fun ω => orig ω = move (orig u)) :=
      signing_cell_mass coins hu valid ((order (advice d plan u) (en.seed u)).keeps _ valid)
    rw [eq, equal]
    exact Rat.le_refl
  · rw [d.law.probability_of_disjoint_support _ (fun ω hw hit => has ⟨ω, hw, hit⟩)]
    exact (d.law.probability_bounds _).1

end TlsAuthentication.Foundations.Signatures
