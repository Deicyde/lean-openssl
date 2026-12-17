module

public import Init.Data.Rat.Lemmas

/-!
# Finite random tapes and observable failure probabilities

Each atom can encode all the randomness for a joint experiment, including the host,
the network scheduler and the peer. Repeated atoms accumulate weight. No independence
assumption is imposed. A denominator shared by both executions makes their probabilities
exact rationals.
-/

namespace TlsAuthentication.Composition

/-- A finite weighted sample space. Positive total weight rules out an empty law. -/
public structure Law (Ω : Type) where
  weights : List (Ω × Nat)
  positive : 0 < (weights.map Prod.snd).sum

namespace Law

open scoped Classical
variable {Ω : Type} (d : Law Ω)

/-- Zero-weight atoms do not require coverage or termination proofs. -/
@[expose] public def support (ω : Ω) : Prop :=
  ∃ n, (ω, n) ∈ d.weights ∧ 0 < n

@[expose] public def total : Nat := (d.weights.map Prod.snd).sum

@[expose] public noncomputable def mass (P : Ω → Prop) : Nat :=
  (d.weights.map fun x => if P x.1 then x.2 else 0).sum

@[expose] public noncomputable def probability (P : Ω → Prop) : Rat :=
  (d.mass P : Rat) / d.total

public theorem total_pos : 0 < (d.total : Rat) := Rat.natCast_pos.mpr d.positive

private theorem sum_le_add (xs : List (Ω × Nat)) (f g b : Ω × Nat → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x + b x) :
    (xs.map f).sum ≤ (xs.map g).sum + (xs.map b).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have head := h x List.mem_cons_self
    have tail := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    omega

public theorem mass_le_total (P : Ω → Prop) : d.mass P ≤ d.total := by
  unfold mass total
  induction d.weights with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (by split <;> omega) ih

public theorem probability_bounds (P : Ω → Prop) :
    0 ≤ d.probability P ∧ d.probability P ≤ 1 := by
  have pos := d.total_pos
  have nz := (Rat.lt_iff_le_and_ne.mp pos).2.symm
  constructor
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [probability, Rat.div_mul_cancel nz, Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr (d.mass_le_total P)

/-- Pointwise equality of event predicates is needed only on the support. -/
public theorem probability_congr {P Q : Ω → Prop}
    (h : ∀ ω, d.support ω → (P ω ↔ Q ω)) :
    d.probability P = d.probability Q := by
  have eq : d.mass P = d.mass Q := by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨ω, n⟩ he
    cases n with
    | zero => simp
    | succ n => simp [h ω ⟨_, he, Nat.succ_pos _⟩]
  rw [probability, probability, eq]

@[simp] public theorem probability_true : d.probability (fun _ => True) = 1 := by
  have all : d.mass (fun _ => True) = d.total := by simp [mass, total]
  have nz := (Rat.lt_iff_le_and_ne.mp d.total_pos).2.symm
  rw [probability, all]
  simpa only [Rat.one_mul] using Rat.mul_div_cancel (a := 1) nz

@[simp] public theorem probability_false : d.probability (fun _ => False) = 0 := by
  have none : d.mass (fun _ => False) = 0 := by
    simp [mass, List.map_const', List.sum_replicate_nat]
  rw [probability, none, Rat.div_def]
  exact Rat.zero_mul _

public theorem exists_support : ∃ ω, d.support ω := by
  apply Classical.byContradiction
  intro h
  have eq := d.probability_congr (P := fun _ => True) (Q := fun _ => False)
    fun ω hω => (h ⟨ω, hω⟩).elim
  rw [probability_true, probability_false] at eq
  exact (by decide : (1 : Rat) ≠ 0) eq

/-- Outside the exceptional event, an occurrence of P implies Q. Exceptional atoms
are charged at their full weight, with no conditioning on successful runs. -/
public theorem probability_le_add {P Q Bad : Ω → Prop}
    (h : ∀ ω, d.support ω → ¬ Bad ω → P ω → Q ω) :
    d.probability P ≤ d.probability Q + d.probability Bad := by
  have le : d.mass P ≤ d.mass Q + d.mass Bad := by
    unfold mass
    apply sum_le_add
    rintro ⟨ω, n⟩ he
    cases n with
    | zero => simp
    | succ n =>
      have good := h ω ⟨_, he, Nat.succ_pos _⟩
      by_cases bad : Bad ω
      · simp [bad]
        split <;> omega
      · by_cases p : P ω
        · simp [p, good bad p]
        · simp [p]
  have pos := d.total_pos
  have nz := (Rat.lt_iff_le_and_ne.mp pos).2.symm
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.add_mul, probability, probability, probability, Rat.div_mul_cancel nz,
      Rat.div_mul_cancel nz, Rat.div_mul_cancel nz, ← Rat.natCast_add]
  exact Rat.natCast_le_natCast.mpr le

end Law
end TlsAuthentication.Composition
