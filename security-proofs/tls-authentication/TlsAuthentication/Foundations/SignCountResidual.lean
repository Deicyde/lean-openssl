module

public import TlsAuthentication.Foundations.SignCountCover
import all TlsAuthentication.Foundations.SignatureZero

/-!
# Exact count formulation of the signing obligation

For a fixed error keep exactly the work and mass cutoffs of Residual.
When the assertion is to hold at every error, one positive error below
the mass ceiling for one key suffices. Empty cells need no matching,
and affordable tables already have a checked player.
-/

namespace TlsAuthentication.Foundations.Signatures.TapeCount
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {r : Recorder} {ε : Rat}

/-- At one fixed error, the original obligation is exactly a lower bound
on the number of successful tapes of one eligible player at each seed. -/
public theorem residual_iff (env : Conditional.Environment d plan en q) :
    Residual d plan en q r ε ↔
    (0 < ε → ε < 1 → ∀ a z,
      q.work < tableWork q (rows d plan r q a z).length →
      ε < ((rows d plan r q a z).length : Rat) * keyMassLimit →
      ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ seed,
        (tapes d plan en seed (Cell d plan r q a z)).length ≤
          (tapes d plan en seed (Wins d plan p)).length) := by
  unfold Residual
  simp only [covers_iff env.registry env.coins]

/-- The cutoffs can be removed at any positive error below the
one-key ceiling, without assuming a security bound at that error. -/
public theorem covers_of_small (env : Conditional.Environment d plan en q)
    (pos : 0 < ε) (low : ε < keyMassLimit) (h : Residual d plan en q r ε)
    (a : d.Attacker) (z : Advice d) : Covers d plan en q r a z := by
  by_cases paid : tableWork q (rows d plan r q a z).length ≤ q.work
  · exact covers_same (sparse_cell env r a z paid)
  by_cases someRow : 1 ≤ (rows d plan r q a z).length
  · have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr someRow)
      (by decide +kernel : 0 ≤ keyMassLimit)
    have threshold : keyMassLimit ≤ ((rows d plan r q a z).length : Rat) * keyMassLimit := by
      change (1 : Rat) * keyMassLimit ≤ _ at le
      rwa [Rat.one_mul] at le
    exact h pos (Rat.not_le.mp (fun h1 => Rat.not_le.mpr low
      (Rat.le_trans (by decide +kernel : keyMassLimit ≤ 1) h1))) a z
      (Nat.lt_of_not_ge paid) (Rat.not_le.mp (fun h2 => Rat.not_le.mpr low (Rat.le_trans threshold h2)))
  let m : Oracle.Move := ⟨0,0,[],[]⟩
  refine covers_same ⟨Oracle.CopyMove.player q.endpoint m,
    Oracle.CopyMove.eligible _ _ (by decide) (by decide) (copy_price env),?_⟩
  intro u hu hit
  exact (someRow (List.length_pos_of_mem (cell_mem hu hit))).elim

/-- Quantifying over all error parameters requires only one fixed positive
error below the one-key ceiling. This is a statement about the construction
of a player, not a bound on the signing game at that chosen error. -/
public theorem all_iff (env : Conditional.Environment d plan en q) :
    (∀ ε, Residual d plan en q r ε) ↔
    ∀ a z, ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ seed,
      (tapes d plan en seed (Cell d plan r q a z)).length ≤
        (tapes d plan en seed (Wins d plan p)).length := by
  constructor
  · intro h a z
    exact (covers_iff env.registry env.coins).mp
      (covers_of_small (ε := 1 / 2^129) env (by decide +kernel) (by decide +kernel) (h _) a z)
  intro counts ε _ _ a z _ _
  exact (covers_iff env.registry env.coins).mpr (counts a z)

end TlsAuthentication.Foundations.Signatures.TapeCount
