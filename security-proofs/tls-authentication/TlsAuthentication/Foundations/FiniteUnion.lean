module

public import TlsAuthentication.Probability

namespace TlsAuthentication.Composition.Law

/-- Uniform finite union bound on the original weighted sample space. -/
public theorem union_bound {Ω : Type} (law : Law Ω) (n : Nat) (P : Nat → Ω → Prop) (b : Rat)
    (each : ∀ i, i < n → law.probability (P i) ≤ b) :
    law.probability (fun ω => ∃ i, i < n ∧ P i ω) ≤ (n : Rat) * b := by
  induction n with
  | zero =>
    simp only [Nat.not_lt_zero,false_and,exists_false,Law.probability_false]
    change (0 : Rat) ≤ 0 * b
    rw [Rat.zero_mul]
    exact Rat.le_refl
  | succ n ih =>
    have cover := law.probability_le_add
      (P := fun ω => ∃ i, i < n+1 ∧ P i ω)
      (Q := fun ω => ∃ i, i < n ∧ P i ω) (Bad := P n) (by
        rintro ω _ excluded ⟨i,lt,p⟩
        have ne : i ≠ n := by rintro rfl; exact excluded p
        exact ⟨i,by omega,p⟩)
    have first := ih fun i hi => each i (by omega)
    have last := each n (Nat.lt_succ_self _)
    rw [Rat.natCast_add,Rat.add_mul,show ((1 : Nat) : Rat) = 1 from rfl,Rat.one_mul]
    exact Rat.le_trans cover (Rat.le_trans (Rat.add_le_add_right.mpr first)
      (Rat.add_le_add_left.mpr last))

end TlsAuthentication.Composition.Law
