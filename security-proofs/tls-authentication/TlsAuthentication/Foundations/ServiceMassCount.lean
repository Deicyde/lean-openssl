module

public import TlsAuthentication.Foundations.IndepCoins
public import TlsAuthentication.Foundations.ReplayMass
import all TlsAuthentication.Foundations.IndepCoins
import TlsAuthentication.Witness.Dispersion

/-!
# Counting service tapes on the support of an arbitrary event

An event can depend on the whole sample. A supported tape value is
counted once even when several positive atoms yield it. Zero-weight
atoms do not contribute. No injectivity of the sampler is required.
-/
namespace TlsAuthentication.Foundations.ServiceMass
open Targets Composition Witness
open scoped Classical

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

private noncomputable def distinct : List A → List A
  | [] => []
  | a :: xs => if a ∈ xs then distinct xs else a :: distinct xs

private theorem mem_distinct {x : A} {xs : List A} : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [distinct]
    split
    · rename_i ha
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ ha) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

private theorem distinct_nodup (xs : List A) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i ha
      exact List.nodup_cons.mpr ⟨fun h => ha (mem_distinct.mp h), ih⟩

public noncomputable def hits (law : Law Ω) (f : Ω → A) (P : Ω → Prop) : List A :=
  distinct ((law.weights.filter fun w => decide (0 < w.2 ∧ P w.1)).map (fun w => f w.1))

public theorem nodup (law : Law Ω) (f : Ω → A) (P : Ω → Prop) :
    (hits law f P).Nodup := distinct_nodup _

public theorem mem_hits (law : Law Ω) (f : Ω → A) (P : Ω → Prop) (x : A) :
    x ∈ hits law f P ↔ ∃ ω, law.support ω ∧ f ω = x ∧ P ω := by
  rw [hits, mem_distinct, List.mem_map]
  constructor
  · rintro ⟨⟨ω, n⟩, mem, eq⟩
    obtain ⟨hw, yes⟩ := List.mem_filter.mp mem
    obtain ⟨hn, answer⟩ := of_decide_eq_true yes
    exact ⟨ω, ⟨n, hw, hn⟩, eq, answer⟩
  · rintro ⟨ω, ⟨n, hw, hn⟩, eq, answer⟩
    exact ⟨(ω, n), List.mem_filter.mpr ⟨hw, decide_eq_true ⟨hn, answer⟩⟩, eq⟩

public theorem covered (law : Law Ω) (f : Ω → A) (P : Ω → Prop) :
    law.probability P ≤ law.probability (fun ω => f ω ∈ hits law f P) := by
  have le := law.probability_le_add (P := P) (Q := fun ω => f ω ∈ hits law f P)
    (Bad := fun _ => False) (fun ω hw _ h => (mem_hits _ _ _ _).mpr ⟨ω,hw,rfl,h⟩)
  rwa [law.probability_false,Rat.add_zero] at le

@[expose] public def width (plan : ServicePlan S) (en : Enrollment Ω) : Nat :=
  plan.slots * (96 + en.signWidth)

public noncomputable def tapes (d : Deployment Ω S) (plan : ServicePlan S) (P : Ω → Prop) :=
  hits d.law (serviceTape d plan) P

public theorem tape_uniform (coins : IndependentCoins d plan en) :
    Oracle.Uniform d.law (serviceTape d plan) (width plan en) := by
  constructor
  · intro ω hw
    have len := coins.joint.1 ω hw
    rw [List.length_append,coins.seedLength ω hw] at len
    exact Nat.add_left_cancel len
  · intro bs len
    rw [IndependentCoins.transfer coins (fun _ ys => ys = bs),
      tensor_right _ _ (fun ys => ys = bs)]
    exact (bytes_uniform _).2 _ len

public theorem mass (coins : IndependentCoins d plan en) (P : Ω → Prop) :
    d.law.probability P * (256 : Rat) ^ (plan.slots * (96 + en.signWidth)) ≤
      ((tapes d plan P).length : Rat) := by
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (covered d.law (serviceTape d plan) P)
    (Rat.le_of_lt (Rat.pow_pos (by decide : (0 : Rat) < 256)))) ?_
  exact uniform_cover (tape_uniform coins) (fun x => x ∈ tapes d plan P)
    (tapes d plan P) (fun _ _ h => h)

end TlsAuthentication.Foundations.ServiceMass
