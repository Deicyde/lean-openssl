module

public import TlsAuthentication.Foundations.SignOrderBlocks
import all TlsAuthentication.Foundations.SignOrderBlocks
import all TlsAuthentication.Foundations.IndepSign

/-! # Point masses for a fixed seed and an independent advice value -/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

/-- The observable data on which the reduction may depend. -/
@[expose] public def signingCell (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (ω : Ω) : Advice d × Bytes × List Bytes :=
  (advice d plan ω, en.seed ω, signingTapes d plan ω)

private theorem atom_scaled (coins : IndependentCoins d plan en)
    {u : Ω} (hu : d.law.support u) {xs : List Bytes} (shape : Blocks plan.slots en.signWidth xs) :
    d.law.probability (fun ω => signingCell d plan en ω = (advice d plan u, en.seed u, xs)) *
      (256 : Rat)^((d.limits.rounds + 1) * d.limits.bytesPerPart) *
      (256 : Rat)^(en.width + plan.slots * en.signWidth + plan.slots * 96) = 1 := by
  let code := fun (seed : Bytes) (s : S) =>
    (seed ++ ((List.range plan.slots).map (plan.signCoins s)).flatten) ++
      (List.range plan.slots).flatMap (d.server.ephemeral s)
  let target := (en.seed u ++ xs.flatten) ++ ephemeralTape d plan u
  have length : target.length = en.width + plan.slots * en.signWidth + plan.slots * 96 := by
    have expected := (regrouped coins).1 u hu
    simpa only [target, List.length_append, shape.size, (signing_blocks coins u hu).size] using expected
  let E := fun seed s => code seed s = target
  have eq : d.law.probability (fun ω => signingCell d plan en ω = (advice d plan u, en.seed u, xs)) =
      d.law.probability (fun ω => E (en.seed ω) (d.initial ω) ∧ hostGrid d ω = hostGrid d u) := by
    apply d.law.probability_congr
    intro ω hw
    change (signingCell d plan en ω = (advice d plan u, en.seed u, xs)) ↔
      ((en.seed ω ++ (signingTapes d plan ω).flatten) ++ ephemeralTape d plan ω = target ∧
        hostGrid d ω = hostGrid d u)
    simp only [signingCell, advice, Prod.mk.injEq, target]
    constructor
    · rintro ⟨⟨ephemeral, grid⟩, seed, tapes⟩
      rw [ephemeral, seed, tapes, grid]
      exact ⟨rfl, rfl⟩
    · rintro ⟨same, grid⟩
      have blocks := signing_blocks coins ω hw
      obtain ⟨pre, ep⟩ := List.append_inj same (by
        rw [List.length_append, List.length_append, blocks.size, shape.size, coins.seedLength ω hw,
          coins.seedLength u hu])
      obtain ⟨seed, flat⟩ := List.append_inj pre ((coins.seedLength ω hw).trans (coins.seedLength u hu).symm)
      exact ⟨⟨ep, grid⟩, seed, blocks.join_injective shape flat⟩
  rw [eq, IndependentCoins.host_given coins E (hostGrid d u)]
  exact (regrouped coins).2 target length

private theorem unscale {a b : Rat} {n : Nat}
    (eq : a * (256 : Rat)^n = b * (256 : Rat)^n) : a = b := by
  have nz := (Rat.lt_iff_le_and_ne.mp (Rat.pow_pos (n := n) (by decide : (0 : Rat) < 256))).2.symm
  have both := congrArg (· / (256 : Rat)^n) eq
  rwa [Rat.mul_div_cancel nz, Rat.mul_div_cancel nz] at both

/-- Every complete signing tape of the specified dimensions has precisely
the same joint mass with this fixed seed and advice. -/
public theorem signing_cell_mass (coins : IndependentCoins d plan en)
    {u : Ω} (hu : d.law.support u) {xs ys : List Bytes}
    (hx : Blocks plan.slots en.signWidth xs) (hy : Blocks plan.slots en.signWidth ys) :
    d.law.probability (fun ω => signingCell d plan en ω = (advice d plan u, en.seed u, xs)) =
      d.law.probability (fun ω => signingCell d plan en ω = (advice d plan u, en.seed u, ys)) :=
  unscale (unscale ((atom_scaled coins hu hx).trans (atom_scaled coins hu hy).symm))

end TlsAuthentication.Foundations.Signatures
