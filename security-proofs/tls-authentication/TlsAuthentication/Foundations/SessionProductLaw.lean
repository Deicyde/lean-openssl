module

public import TlsAuthentication.Foundations.SessionReduction
public import TlsAuthentication.Foundations.NonceTape

/-!
# A common extension for the session games

A trial has the original sample, an additional independent reserve for the
channel games, and a generator challenge split at its first 32 bytes. The
reserve size is arbitrary. No player is given its own challenge as advice.
-/

namespace TlsAuthentication.Foundations.Origins.SessionProduct
open Targets Composition Witness

attribute [local irreducible] bytes

variable {Ω A : Type} (base : Law Ω) (q : Resources) (n : Nat)

public abbrev Draw (Ω : Type) := Generator.Trial (Ω × Bytes)

@[expose] public def law : Law (Draw Ω) :=
  Generator.trialLaw (extend base n) (q.draws - 32)

@[expose] public def project (x : Draw Ω) := x.1.1

@[expose] public def reserve (x : Draw Ω) := x.1.2

@[expose] public def nonce (x : Draw Ω) := x.2.1

@[expose] public def suffix (x : Draw Ω) := x.2.2

public theorem support (x : Draw Ω) :
    (law base q n).support x ↔ base.support (project x) ∧ (reserve x).length = n ∧
      (nonce x).length = 32 ∧ (suffix x).length = q.draws - 32 := by
  rw [law, Generator.trial_support, extend_support, and_assoc]
  rfl

/-- Exact original marginal, including repeated atoms of positive weight. -/
public theorem marginal (E : Ω → Prop) :
    (law base q n).probability (fun x => E (project x)) = base.probability E :=
  (Generator.trial_product (extend base n) (q.draws - 32)).2.1 (fun y => E y.1) |>.trans
    ((Witness.product base n).2.1 E)

/-- The challenge tape is all and only the ideal generator bytes. -/
public theorem product (width : 32 ≤ q.draws) :
    Generator.Product base (law base q n) project Generator.tape q.generator.bytesPerPart := by
  change Generator.Product _ _ _ _ q.draws
  have joint := Generator.trial_product (extend base n) (q.draws - 32)
  rw [Nat.add_sub_of_le width] at joint
  refine ⟨joint.1, marginal base q n, ?_⟩
  intro E bs len
  exact (joint.2.2 (fun y => E y.1) bs len).trans ((Witness.product base n).2.1 E)

/-- An observation available to the compiler and a uniform tape hidden
from it. Independence here is an equality of finite-law probabilities. -/
public structure Split (d : Law Ω) (aux : Ω → A) (tape : Ω → Bytes) (size : Nat) : Prop where
  uniform : Oracle.Uniform d tape size
  joint : ∀ a b, d.probability (fun x => aux x = a ∧ tape x = b) =
    d.probability (fun x => aux x = a) * d.probability (fun x => tape x = b)

public abbrev EligiblePlayer (l : Limits) := {p : Oracle.Player // Oracle.Eligible l p}

/-- Deterministic compilation from the independent part preserves independence
of the full player description, even if several samples compile to one player. -/
@[expose] public def Split.challenge {d : Law Ω} {aux : Ω → A} {tape : Ω → Bytes}
    {size : Nat} {l : Limits} (s : Split d aux tape size) (choose : A → EligiblePlayer l) :
    Oracle.Challenge d l size where
  tape := tape
  player := fun x => choose (aux x)
  uniform := s.uniform
  independent := by
    apply d.swap_joint tape (fun x => choose (aux x))
    intro b p
    exact d.independent_event tape aux (d.swap_joint aux tape s.joint) b
      (fun x => choose (aux x) = p) (by intro x y _ _ eq; rw [eq])

/-- The full original draw, reserve and unused generator suffix can be
fixed before seeing the first 32 challenge bytes. -/
public theorem nonce_split :
    Split (law base q n) (fun x => (x.1, suffix x)) nonce 32 :=
  ⟨Generator.nonce_uniform _ _, Generator.nonce_joint _ _⟩

@[expose] public def nonceChallenge
    (choose : (Ω × Bytes) × Bytes → EligiblePlayer (q.limits 1)) :
    Oracle.Challenge (law base q n) (q.limits 1) 32 :=
  (nonce_split base q n).challenge choose

/-- Before opening the reserve the whole original draw and the full
generator experiment are available as independent auxiliary data. -/
public theorem reserve_split :
    Split (law base q n) (fun x => (project x, x.2)) reserve n := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun x hx => ((support base q n x).mp hx).2.1, ?_⟩
    intro bs len
    simp only [law, Generator.trialLaw, reserve, extend]
    rw [tensor_left _ _ (fun x : Ω × Bytes => x.2 = bs), tensor_right _ _ (· = bs)]
    exact (bytes_uniform n).2 bs len
  · rintro ⟨ω, rest⟩ bs
    simp only [law, Generator.trialLaw, project, reserve, Prod.mk.injEq, extend]
    let extra := extend (bytes 32) (q.draws - 32)
    have first := (tensor (tensor base (bytes n)) extra).probability_congr
      (P := fun x => (x.1.1 = ω ∧ x.2 = rest) ∧ x.1.2 = bs)
      (Q := fun x => (x.1.1 = ω ∧ x.1.2 = bs) ∧ x.2 = rest)
      (by intro x _; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩)
    refine first.trans ?_
    rw [tensor_probability _ _ (fun x : Ω × Bytes => x.1 = ω ∧ x.2 = bs) (· = rest),
      tensor_probability _ _ (· = ω) (· = bs),
      tensor_probability _ _ (fun x : Ω × Bytes => x.1 = ω) (· = rest),
      tensor_left _ _ (· = ω), tensor_left _ _ (fun x : Ω × Bytes => x.2 = bs),
      tensor_right _ _ (· = bs), Rat.mul_assoc, Rat.mul_assoc,
      Rat.mul_comm ((bytes n).probability _)]
    rfl

end TlsAuthentication.Foundations.Origins.SessionProduct
