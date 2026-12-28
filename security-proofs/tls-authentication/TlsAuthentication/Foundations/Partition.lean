module

public import TlsAuthentication.Probability

/-!
# Selecting an independent input to a finite experiment

The partition uses only values attained by the finite list of weighted atoms.
It works for function-valued observations and for laws with repeated atoms
or zero weights, without a finite enumeration of the observation type.
-/

namespace TlsAuthentication.Composition.Law

variable {Ω α β : Type} (d : Law Ω)

public theorem probability_of_disjoint_support (P : Ω → Prop)
    (empty : ∀ ω, d.support ω → P ω → False) : d.probability P = 0 := by
  rw [← d.probability_false]
  exact d.probability_congr fun ω hw => ⟨empty ω hw, False.elim⟩

public theorem probability_split (P A : Ω → Prop) :
    d.probability P = d.probability (fun ω => A ω ∧ P ω) +
      d.probability (fun ω => ¬ A ω ∧ P ω) := by
  have split : d.mass P = d.mass (fun ω => A ω ∧ P ω) +
      d.mass (fun ω => ¬ A ω ∧ P ω) := by
    unfold mass
    induction d.weights with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      by_cases h : A x.1 <;> by_cases p : P x.1 <;> simp [h, p] <;> omega
  unfold probability
  rw [split, Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]

/-- An additive relation on two event probabilities holds globally when it
holds in every cell of an observation. No conditioning or division by a
cell's probability is used. -/
public theorem by_cells (f : Ω → α) (P Q : Ω → Prop) (R : Rat → Rat → Prop)
    (zero : R 0 0)
    (add : ∀ x y u v, R x y → R u v → R (x + u) (y + v))
    (cells : ∀ a, R (d.probability fun ω => f ω = a ∧ P ω)
      (d.probability fun ω => f ω = a ∧ Q ω)) :
    R (d.probability P) (d.probability Q) := by
  have covered : ∀ ω, d.support ω → P ω ∨ Q ω →
      f ω ∈ d.weights.map (fun e => f e.1) := by
    rintro ω ⟨n, mem, _⟩ _
    exact List.mem_map.mpr ⟨(ω, n), mem, rfl⟩
  generalize d.weights.map (fun e => f e.1) = xs at covered
  induction xs generalizing P Q with
  | nil =>
    rw [d.probability_of_disjoint_support P (fun ω h p => by
          simpa using covered ω h (.inl p)),
        d.probability_of_disjoint_support Q (fun ω h q => by
          simpa using covered ω h (.inr q))]
    exact zero
  | cons a xs ih =>
    rw [d.probability_split P (fun ω => f ω = a), d.probability_split Q (fun ω => f ω = a)]
    apply add _ _ _ _ (cells a)
    apply ih
    · intro b
      by_cases eq : b = a
      · subst b
        rw [d.probability_of_disjoint_support _ (fun _ _ p => p.2.1 p.1),
            d.probability_of_disjoint_support _ (fun _ _ q => q.2.1 q.1)]
        exact zero
      · have restrict (E : Ω → Prop) :
            d.probability (fun ω => f ω = b ∧ ¬ f ω = a ∧ E ω) =
            d.probability (fun ω => f ω = b ∧ E ω) :=
          d.probability_congr fun _ _ =>
            ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => eq (h.1.symm.trans e), h.2⟩⟩
        rw [restrict P, restrict Q]
        exact cells b
    · rintro ω hw (⟨ne, p⟩ | ⟨ne, q⟩)
      · exact (List.mem_cons.mp (covered ω hw (.inl p))).resolve_left ne
      · exact (List.mem_cons.mp (covered ω hw (.inr q))).resolve_left ne

/-- Exchange the roles of the ticket and observation in a pointwise
factorization of their joint law. -/
public theorem swap_joint (f : Ω → α) (g : Ω → β)
    (joint : ∀ a b, d.probability (fun ω => f ω = a ∧ g ω = b) =
      d.probability (fun ω => f ω = a) * d.probability (fun ω => g ω = b)) :
    ∀ b a, d.probability (fun ω => g ω = b ∧ f ω = a) =
      d.probability (fun ω => g ω = b) * d.probability (fun ω => f ω = a) := by
  intro b a
  rw [d.probability_congr (P := fun ω => g ω = b ∧ f ω = a)
        (Q := fun ω => f ω = a ∧ g ω = b) (fun _ _ => and_comm),
      joint a b, Rat.mul_comm]

/-- Independence of point observations implies independence of any event
constant on the supported fibers of the second observation. -/
public theorem independent_event (f : Ω → α) (g : Ω → β)
    (joint : ∀ a b, d.probability (fun ω => f ω = a ∧ g ω = b) =
      d.probability (fun ω => f ω = a) * d.probability (fun ω => g ω = b))
    (a : α) (E : Ω → Prop)
    (fixed : ∀ u v, d.support u → d.support v → g u = g v → (E u ↔ E v)) :
    d.probability (fun ω => f ω = a ∧ E ω) =
      d.probability (fun ω => f ω = a) * d.probability E := by
  refine d.by_cells g (fun ω => f ω = a ∧ E ω) E
    (fun x y => x = d.probability (fun ω => f ω = a) * y)
    (Rat.mul_zero _).symm ?_ ?_
  · intro x y u v hx hu
    rw [Rat.mul_add, hx, hu]
  · intro b
    by_cases hit : ∃ u, d.support u ∧ g u = b ∧ E u
    · obtain ⟨u, hu, gu, eu⟩ := hit
      have onCell (v : Ω) (hv : d.support v) (gv : g v = b) : E v :=
        (fixed u v hu hv (gu.trans gv.symm)).mp eu
      rw [d.probability_congr (Q := fun ω => f ω = a ∧ g ω = b)
            (fun v hv => ⟨fun h => ⟨h.2.1, h.1⟩,
              fun h => ⟨h.2, h.1, onCell v hv h.2⟩⟩),
          d.probability_congr (P := fun ω => g ω = b ∧ E ω) (Q := fun ω => g ω = b)
            (fun v hv => ⟨And.left, fun gv => ⟨gv, onCell v hv gv⟩⟩)]
      exact joint a b
    · rw [d.probability_of_disjoint_support _ (fun ω hw h => hit ⟨ω, hw, h.1, h.2.2⟩),
          d.probability_of_disjoint_support (fun ω => g ω = b ∧ E ω)
            (fun ω hw h => hit ⟨ω, hw, h⟩), Rat.mul_zero]

/-- A random choice among uniformly bounded tests incurs no multiplicity
factor if each test is independent of the event that selects it. -/
public theorem selection_bound (f : Ω → α) (P : Ω → Prop) (Q : α → Ω → Prop) (ε : Rat)
    (covers : ∀ ω, d.support ω → P ω → Q (f ω) ω)
    (bound : ∀ a, d.probability (Q a) ≤ ε)
    (independent : ∀ a, d.probability (fun ω => f ω = a ∧ Q a ω) =
      d.probability (fun ω => f ω = a) * d.probability (Q a)) :
    d.probability P ≤ ε := by
  have goal : d.probability P ≤ d.probability (fun _ => True) * ε := by
    refine d.by_cells f P (fun _ => True) (fun x y => x ≤ y * ε)
      (by rw [Rat.zero_mul]; exact Rat.le_refl) ?_ ?_
    · intro x y u v hx hu
      rw [Rat.add_mul]
      exact Rat.le_trans (Rat.add_le_add_right.mpr hx) (Rat.add_le_add_left.mpr hu)
    · intro a
      have sub := d.probability_le_add (P := fun ω => f ω = a ∧ P ω)
        (Q := fun ω => f ω = a ∧ Q a ω) (Bad := fun _ => False)
        (fun ω hw _ h => ⟨h.1, h.1 ▸ covers ω hw h.2⟩)
      rw [d.probability_false, Rat.add_zero, independent] at sub
      simp only [and_true]
      exact Rat.le_trans sub (Rat.mul_le_mul_of_nonneg_left (bound a)
        (d.probability_bounds _).1)
  rwa [d.probability_true, Rat.one_mul] at goal

public theorem selection_bound_of_joint (f : Ω → α) (g : Ω → β)
    (P : Ω → Prop) (Q : α → Ω → Prop) (ε : Rat)
    (covers : ∀ ω, d.support ω → P ω → Q (f ω) ω)
    (bound : ∀ a, d.probability (Q a) ≤ ε)
    (joint : ∀ a b, d.probability (fun ω => f ω = a ∧ g ω = b) =
      d.probability (fun ω => f ω = a) * d.probability (fun ω => g ω = b))
    (fixed : ∀ a u v, d.support u → d.support v → g u = g v → (Q a u ↔ Q a v)) :
    d.probability P ≤ ε :=
  d.selection_bound f P Q ε covers bound fun a => d.independent_event f g joint a (Q a) (fixed a)

end TlsAuthentication.Composition.Law
