module

public import TlsAuthentication.Witness.Uniform
public import TlsAuthentication.Calibration

/-!
# From bounded key preimages to the enrollment probability limit

Counting is over supported seeds. A cover may contain duplicates and irrelevant
strings. The two marginal results let a key sampler use either half of a 64-byte
seed, with no assumptions about how the other half is used.
-/
namespace TlsAuthentication.Witness
open Composition Targets Foundations
open scoped Classical

variable {Ω Ξ : Type} {d : Law Ω} {e : Law Ξ} {f : Ω → Bytes} {g : Ξ → Bytes} {n : Nat}

/-- Count distinct qualifying strings in a list, ignoring later duplicates. -/
private noncomputable def hits (n : Nat) (P : Bytes → Prop) : List Bytes → Nat
  | [] => 0
  | x :: xs => (if P x ∧ x.length = n then 1 else 0) +
      hits n (fun y => P y ∧ y ≠ x) xs

private theorem hits_le (n : Nat) (P : Bytes → Prop) (xs : List Bytes) :
    hits n P xs ≤ xs.length := by
  induction xs generalizing P with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have tail := ih (fun y => P y ∧ y ≠ x)
    rw [hits, List.length_cons]
    split <;> omega

private theorem split_probability (d : Law Ω) (P Q : Ω → Prop) :
    d.probability P = d.probability (fun ω => P ω ∧ Q ω) +
      d.probability (fun ω => P ω ∧ ¬ Q ω) := by
  have mass : d.mass P = d.mass (fun ω => P ω ∧ Q ω) +
      d.mass (fun ω => P ω ∧ ¬ Q ω) := by
    unfold Law.mass
    induction d.weights with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases h : Q a.1 <;> simp only [h, and_true, and_false, not_true, not_false_eq_true,
        ite_false, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm]
  rw [Law.probability, mass, Rat.natCast_add, Rat.div_def, Rat.add_mul]
  rfl

private theorem uniform_count (u : Oracle.Uniform d f n) (P : Bytes → Prop)
    (xs : List Bytes) (cover : ∀ ω, d.support ω → P (f ω) → f ω ∈ xs) :
    d.probability (fun ω => P (f ω)) * (256 : Rat)^n = (hits n P xs : Rat) := by
  induction xs generalizing P with
  | nil =>
    have eq := d.probability_congr (P := fun ω => P (f ω)) (Q := fun _ => False)
      (fun ω hw => iff_false_intro fun hp => List.not_mem_nil (cover ω hw hp))
    rw [eq, Law.probability_false, Rat.zero_mul]
    rfl
  | cons x xs ih =>
    have tail := ih (fun y => P y ∧ y ≠ x) (by
      intro ω hw h
      exact (List.mem_cons.mp (cover ω hw h.1)).resolve_left h.2)
    rw [split_probability d (fun ω => P (f ω)) (fun ω => f ω = x), Rat.add_mul, tail,
      hits, Rat.natCast_add]
    apply congrArg (· + (hits n (fun y => P y ∧ y ≠ x) xs : Rat))
    split
    · rename_i h
      have eq := d.probability_congr (P := fun ω => P (f ω) ∧ f ω = x)
        (Q := fun ω => f ω = x) (by
          intro ω _
          exact ⟨And.right, fun a => ⟨a.symm ▸ h.1, a⟩⟩)
      rw [eq, u.2 x h.2]
      rfl
    · rename_i h
      have eq := d.probability_congr (P := fun ω => P (f ω) ∧ f ω = x)
        (Q := fun _ => False) (by
          intro ω hw
          exact iff_false_intro fun a => h (a.2 ▸ And.intro a.1 (u.1 ω hw)))
      rw [eq, Law.probability_false, Rat.zero_mul]
      rfl

/-- A uniform tape has the same event probabilities under any realization. -/
public theorem uniform_probability (u : Oracle.Uniform d f n) (v : Oracle.Uniform e g n)
    (P : Bytes → Prop) :
    d.probability (fun ω => P (f ω)) = e.probability (fun ξ => P (g ξ)) := by
  let xs := d.weights.map (fun x => f x.1) ++ e.weights.map (fun x => g x.1)
  have hd := uniform_count u P xs (by
    rintro ω ⟨w, hw, _⟩ _
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(ω,w), hw, rfl⟩))
  have he := uniform_count v P xs (by
    rintro ξ ⟨w, hw, _⟩ _
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(ξ,w), hw, rfl⟩))
  have nz := (Rat.lt_iff_le_and_ne.mp (Rat.pow_pos (n := n) (by decide : (0 : Rat) < 256))).2.symm
  have eq := congrArg (· / (256 : Rat)^n) (hd.trans he.symm)
  rwa [Rat.mul_div_cancel nz, Rat.mul_div_cancel nz] at eq

/-- A cover of all length-`n` preimages suffices, including a nonminimal cover. -/
public theorem uniform_cover (u : Oracle.Uniform d f n) (P : Bytes → Prop)
    (xs : List Bytes) (cover : ∀ seed : Bytes, seed.length = n → P seed → seed ∈ xs) :
    d.probability (fun ω => P (f ω)) * (256 : Rat)^n ≤ (xs.length : Rat) := by
  rw [uniform_count u P xs (fun ω hw => cover _ (u.1 ω hw))]
  exact Rat.natCast_le_natCast.mpr (hits_le n P xs)

/-- The prefix of a uniform string has exactly the shorter uniform law. -/
public theorem take_probability (m n : Nat) (P : Bytes → Prop) :
    (bytes (m+n)).probability (fun s => P (s.take m)) = (bytes m).probability P := by
  refine (uniform_probability (bytes_uniform (m+n)) (concat_uniform m n)
    (fun s => P (s.take m))).trans ?_
  refine Eq.trans ?_ (tensor_left (bytes m) (bytes n) P)
  apply Law.probability_congr
  intro ω hw
  have len := ((bytes_support _ _).mp ((tensor_support _ _ _).mp hw).1)
  rw [← len, List.take_left]

/-- The suffix of a uniform string has exactly the shorter uniform law. -/
public theorem drop_probability (m n : Nat) (P : Bytes → Prop) :
    (bytes (m+n)).probability (fun s => P (s.drop m)) = (bytes n).probability P := by
  refine (uniform_probability (bytes_uniform (m+n)) (concat_uniform m n)
    (fun s => P (s.drop m))).trans ?_
  refine Eq.trans ?_ (tensor_right (bytes m) (bytes n) P)
  apply Law.probability_congr
  intro ω hw
  have len := ((bytes_support _ _).mp ((tensor_support _ _ _).mp hw).1)
  rw [← len, List.drop_left]

private theorem key_bound (n k : Nat) (P : Bytes → Prop)
    (cover : ∃ xs : List Bytes, xs.length ≤ k ∧
      ∀ seed : Bytes, seed.length = n → P seed → seed ∈ xs)
    (size : (k : Rat) ≤ keyMassLimit * (256 : Rat)^n) :
    (bytes n).probability P ≤ keyMassLimit := by
  obtain ⟨xs, bound, mem⟩ := cover
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := n) (by decide : (0 : Rat) < 256))
  exact Rat.le_trans (uniform_cover (bytes_uniform n) P xs mem)
    (Rat.le_trans (Rat.natCast_le_natCast.mpr bound) size)

/-- A 512-bit sampler can have up to 2^384 preimages of a fixed key. -/
public theorem small_fiber (P : Bytes → Prop)
    (cover : ∃ xs : List Bytes, xs.length ≤ 2^384 ∧
      ∀ seed : Bytes, seed.length = 64 → P seed → seed ∈ xs) :
    (bytes 64).probability P ≤ keyMassLimit :=
  key_bound 64 (2^384) P cover (by unfold keyMassLimit; decide +kernel)

/-- A 256-bit sampler can have up to 2^128 preimages of a fixed key. -/
public theorem small_fiber32 (P : Bytes → Prop)
    (cover : ∃ xs : List Bytes, xs.length ≤ 2^128 ∧
      ∀ seed : Bytes, seed.length = 32 → P seed → seed ∈ xs) :
    (bytes 32).probability P ≤ keyMassLimit :=
  key_bound 32 (2^128) P cover (by unfold keyMassLimit; decide +kernel)

public theorem small_fiber_take (P : Bytes → Prop)
    (cover : ∃ xs : List Bytes, xs.length ≤ 2^128 ∧
      ∀ seed : Bytes, seed.length = 32 → P seed → seed ∈ xs) :
    (bytes 64).probability (fun s => P (s.take 32)) ≤ keyMassLimit := by
  rw [show 64 = 32 + 32 by rfl, take_probability]
  exact small_fiber32 P cover

public theorem small_fiber_drop (P : Bytes → Prop)
    (cover : ∃ xs : List Bytes, xs.length ≤ 2^128 ∧
      ∀ seed : Bytes, seed.length = 32 → P seed → seed ∈ xs) :
    (bytes 64).probability (fun s => P (s.drop 32)) ≤ keyMassLimit := by
  rw [show 64 = 32 + 32 by rfl, drop_probability]
  exact small_fiber32 P cover

end TlsAuthentication.Witness
