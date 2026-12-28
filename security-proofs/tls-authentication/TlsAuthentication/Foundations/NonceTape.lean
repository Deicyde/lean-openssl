module

public import TlsAuthentication.Witness.Uniform
public import TlsAuthentication.Foundations.Partition
public import TlsAuthentication.Foundations.Signatures

/-!
# Splitting the first post-setup draw from the generator challenge

The full original sample and the entire remaining ideal tape can be fixed
before the independently uniform ClientHello random is drawn. In particular
the bound does not condition on a completed handshake or a successful draw.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Witness

attribute [local irreducible] bytes

variable {Ω : Type} (base : Law Ω) (n : Nat)

public abbrev Trial (Ω : Type) := Ω × Bytes × Bytes

@[expose] public def trialLaw : Law (Trial Ω) := tensor base (extend (bytes 32) n)

@[expose] public def tape (x : Trial Ω) : Bytes := x.2.1 ++ x.2.2

public theorem trial_support (x : Trial Ω) :
    (trialLaw base n).support x ↔ base.support x.1 ∧ x.2.1.length = 32 ∧ x.2.2.length = n := by
  rw [trialLaw, tensor_support, extend_support, bytes_support]

public theorem trial_product :
    Product base (trialLaw base n) Prod.fst tape (32 + n) := by
  have coin := concat_uniform 32 n
  refine ⟨⟨fun x hx => coin.1 _ ((tensor_support _ _ _).mp hx).2, ?_⟩,
    tensor_left _ _, ?_⟩
  · intro bs len
    simp only [trialLaw, tape]
    rw [tensor_right _ _ (fun x : Bytes × Bytes => x.1 ++ x.2 = bs)]
    exact coin.2 _ len
  · intro E bs len
    simp only [trialLaw, tape]
    rw [tensor_probability _ _ E (fun x : Bytes × Bytes => x.1 ++ x.2 = bs),
      Rat.mul_assoc, coin.2 _ len, Rat.mul_one]

public theorem nonce_uniform :
    Oracle.Uniform (trialLaw base n) (fun x => x.2.1) 32 := by
  refine ⟨fun x hx => ((trial_support _ _ _).mp hx).2.1, ?_⟩
  intro bs len
  rw [trialLaw, tensor_right _ _ (fun x : Bytes × Bytes => x.1 = bs), extend,
    tensor_left _ _ (fun x => x = bs)]
  exact (bytes_uniform 32).2 bs len

public theorem nonce_joint (z : Ω × Bytes) (s : Bytes) :
    (trialLaw base n).probability (fun x => (x.1, x.2.2) = z ∧ x.2.1 = s) =
      (trialLaw base n).probability (fun x => (x.1, x.2.2) = z) *
      (trialLaw base n).probability (fun x => x.2.1 = s) := by
  obtain ⟨ω, rest⟩ := z
  simp only [Prod.mk.injEq, and_assoc, trialLaw, extend]
  rw [tensor_probability _ _ (· = ω) (fun x : Bytes × Bytes => x.2 = rest ∧ x.1 = s),
    tensor_probability _ _ (· = ω) (fun x : Bytes × Bytes => x.2 = rest),
    tensor_right _ _ (fun x : Bytes × Bytes => x.1 = s), tensor_right _ _ (· = rest),
    tensor_left _ _ (· = s)]
  rw [(tensor (bytes 32) (bytes n)).probability_congr (P := fun x : Bytes × Bytes => x.2 = rest ∧ x.1 = s)
    (Q := fun x => x.1 = s ∧ x.2 = rest) (fun _ _ => and_comm),
    tensor_probability _ _ (· = s) (· = rest), Rat.mul_comm _ ((bytes n).probability _),
    Rat.mul_assoc]

/-- A family of challengers indexed by all randomness except the nonce
pays the same bound as one player fixed before seeing that nonce. -/
public theorem nonce_bound {l : Limits} {ε : Rat} (hash : TranscriptHashSecurity l ε)
    (P : Trial Ω → Prop)
    (players : ∀ z : Ω × Bytes, ∃ p, Oracle.Eligible l p ∧
      ∀ x : Trial Ω, (trialLaw base n).support x → (x.1, x.2.2) = z → P x →
        TranscriptHash.Win x.2.1 p) :
    (trialLaw base n).probability P ≤ ε := by
  let pick := fun z => Classical.choose (players z)
  have works := fun z => Classical.choose_spec (players z)
  refine Law.selection_bound_of_joint _ (fun x => (x.1, x.2.2)) (fun x => x.2.1)
    P (fun z x => TranscriptHash.Win x.2.1 (pick z)) ε
    (fun x hx hit => (works _).2 x hx rfl hit)
    (fun z => hash _ _ _ (nonce_uniform base n) _ (works z).1) (nonce_joint base n) ?_
  intro z u v _ _ eq
  rw [eq]

end TlsAuthentication.Foundations.Generator
