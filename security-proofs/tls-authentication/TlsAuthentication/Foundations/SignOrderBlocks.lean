module

public import TlsAuthentication.Foundations.SampledSignature
import all TlsAuthentication.Foundations.IndepSign
import all TlsAuthentication.Foundations.IndepSignSplit
import TlsAuthentication.Witness.Dispersion

/-!
# Equal mass of signing tapes with fixed enrollment and advice

The complete interleaved service tape is uniform together with the seed.
Regrouping its fixed-width fields recovers the ordered signing blocks.
Keeping the block count in the invariant also covers a zero signing width.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition
open IndependentCoins Witness

@[expose] public def Blocks (n width : Nat) (xs : List Bytes) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x.length = width

/-- An injective transformation of fixed-width tapes. Only its behavior
on valid inputs is relevant. On this finite domain a left inverse suffices. -/
public structure Reindex (n width : Nat) where
  apply : List Bytes → List Bytes
  keeps : ∀ xs, Blocks n width xs → Blocks n width (apply xs)
  injective : ∀ x y, Blocks n width x → Blocks n width y → apply x = apply y → x = y

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {n width : Nat} {xs ys : List Bytes}

public theorem signing_blocks (h : IndependentCoins d plan en) (ω : Ω) (hw : d.law.support ω) :
    Blocks plan.slots en.signWidth (signingTapes d plan ω) := by
  refine ⟨by simp only [signingTapes, List.length_map, List.length_range], ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact (h.lengths ω hw i (List.mem_range.mp hi)).2

private theorem Blocks.tail {x : Bytes} (ok : Blocks (n+1) width (x :: xs)) :
    Blocks n width xs :=
  ⟨Nat.succ.inj ok.1, fun z hz => ok.2 z (List.mem_cons_of_mem _ hz)⟩

public theorem Blocks.size (ok : Blocks n width xs) : xs.flatten.length = n * width := by
  induction n generalizing xs with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero ok.1
    simp [empty]
  | succ n ih =>
    cases xs with
    | nil => cases ok.1
    | cons x xs =>
      rw [List.flatten_cons, List.length_append, ok.2 x List.mem_cons_self, ih ok.tail,
        Nat.succ_mul, Nat.add_comm]

public theorem Blocks.join_injective (left : Blocks n width xs) (right : Blocks n width ys)
    (same : xs.flatten = ys.flatten) : xs = ys := by
  induction n generalizing xs ys with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero left.1, List.eq_nil_of_length_eq_zero right.1]
  | succ n ih =>
    cases xs with
    | nil => cases left.1
    | cons x xs =>
      cases ys with
      | nil => cases right.1
      | cons y ys =>
        rw [List.flatten_cons, List.flatten_cons] at same
        obtain ⟨head, tail⟩ := List.append_inj same
          ((left.2 x List.mem_cons_self).trans (right.2 y List.mem_cons_self).symm)
        rw [head, ih left.tail right.tail tail]

private theorem regrouped (h : IndependentCoins d plan en) :
    Oracle.Uniform d.law (fun ω => (en.seed ω ++ (signingTapes d plan ω).flatten) ++
      ephemeralTape d plan ω) (en.width + plan.slots * en.signWidth + plan.slots * 96) := by
  have actual (ω : Ω) (hw : d.law.support ω) :
      (ephemeralTape d plan ω).length = plan.slots * 96 ∧
      (signingTapes d plan ω).flatten.length = plan.slots * en.signWidth ∧
      weave 96 en.signWidth plan.slots (ephemeralTape d plan ω) (signingTapes d plan ω).flatten =
        serviceTape d plan ω := by
    simpa only [List.length_range, ephemeralTape, signingTapes, serviceTape] using weave_actual (u := 96) (v := en.signWidth)
      (d.server.ephemeral (d.initial ω)) (plan.signCoins (d.initial ω)) (List.range plan.slots)
      (fun i hi => h.lengths ω hw i (List.mem_range.mp hi))
  exact regroup (seed := en.seed) (x := ephemeralTape d plan)
    (y := fun ω => (signingTapes d plan ω).flatten)
    (fun ω hw => ⟨h.seedLength ω hw, (actual ω hw).1, (actual ω hw).2.1⟩)
    (uniform_congr h.joint (by intro ω hw; rw [(actual ω hw).2.2]))

end TlsAuthentication.Foundations.Signatures
