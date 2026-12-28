module

public import TlsAuthentication.Foundations.SessionProductLaw
import TlsAuthentication.Witness.Dispersion
import all TlsAuthentication.Foundations.IndepSignSplit

/-!
# Taking channel challenges out of the joint reserve

A fixed interval of independent uniform bytes is itself uniform. A
player may use the entire complement of this interval, including every
other reserve byte, as well as the original experiment and generator tape.
-/

namespace TlsAuthentication.Foundations.Origins.SessionProduct
open Targets Composition Witness
attribute [local irreducible] bytes

namespace Split

variable {Ω A : Type} {d : Law Ω} {aux : Ω → A} {t : Ω → Bytes} {m n : Nat}

private theorem reframe {left right : Bytes → Bytes} (s : Split d aux t m)
    (u : Oracle.Uniform d (fun x => right (t x)) n)
    (factors : ∀ a b, d.probability (fun x => left (t x) = a ∧ right (t x) = b) =
      d.probability (fun x => left (t x) = a) * d.probability (fun x => right (t x) = b)) :
    Split d (fun x => (aux x, left (t x))) (fun x => right (t x)) n := by
  refine ⟨u, ?_⟩
  rintro ⟨z, a⟩ b
  have both := d.independent_event aux t s.joint z
    (fun x => left (t x) = a ∧ right (t x) = b) (by intro x y _ _ eq; rw [eq])
  have one := d.independent_event aux t s.joint z
    (fun x => left (t x) = a) (by intro x y _ _ eq; rw [eq])
  simp only [Prod.mk.injEq, and_assoc]
  rw [both, one, factors, Rat.mul_assoc]

private theorem cut (s : Split d aux t (m+n)) :
    Oracle.Uniform d (fun x => (t x).take m) m ∧
    Oracle.Uniform d (fun x => (t x).drop m) n ∧
    ∀ a b, d.probability (fun x => (t x).take m = a ∧ (t x).drop m = b) =
      d.probability (fun x => (t x).take m = a) *
      d.probability (fun x => (t x).drop m = b) := by
  have len : ∀ x, d.support x → ((t x).take m).length = m := by
    intro x hx
    rw [List.length_take, s.uniform.1 x hx]
    omega
  refine ⟨⟨len, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    have eq := uniform_probability s.uniform (bytes_uniform (m+n)) (fun bs => bs.take m = a)
    simp only [id] at eq
    rw [eq, take_probability m n (· = a)]
    exact (bytes_uniform m).2 a ha
  · intro x hx
    rw [List.length_drop, s.uniform.1 x hx]
    omega
  · intro b hb
    have eq := uniform_probability s.uniform (bytes_uniform (m+n)) (fun bs => bs.drop m = b)
    simp only [id] at eq
    rw [eq, drop_probability m n (· = b)]
    exact (bytes_uniform n).2 b hb
  · intro a b
    exact IndependentCoins.split_law (a := fun x => (t x).take m) (b := fun x => (t x).drop m)
      (k := m) (n := n) (uniform_congr s.uniform (fun x _ => (List.take_append_drop m _).symm))
      len (· = a) (· = b)

public theorem first (s : Split d aux t (m+n)) :
    Split d (fun x => (aux x, (t x).drop m)) (fun x => (t x).take m) m := by
  obtain ⟨a, _, pair⟩ := s.cut
  exact s.reframe (left := List.drop m) (right := List.take m) a
    (d.swap_joint (fun x => (t x).take m) (fun x => (t x).drop m) pair)

public theorem suffix (s : Split d aux t (m+n)) :
    Split d (fun x => (aux x, (t x).take m)) (fun x => (t x).drop m) n := by
  obtain ⟨_, b, pair⟩ := s.cut
  exact s.reframe (left := List.take m) (right := List.drop m) b pair

/-- Uniformity and independence for any interval, including either empty end. -/
public theorem interval (s : Split d aux t n) (offset width : Nat) (fit : offset + width ≤ n) :
    Split d (fun x => ((aux x, (t x).take offset), ((t x).drop offset).drop width))
      (fun x => ((t x).drop offset).take width) width := by
  have a : Split d aux t (offset + (width + (n - (offset + width)))) := by
    rw [show offset + (width + (n - (offset + width))) = n by omega]
    exact s
  exact a.suffix.first

end Split

variable {Ω : Type} (base : Law Ω) (q : Resources) (n : Nat)

/-- The player sees the original sample, the complete generator draw
and the reserve bytes before and after the challenge interval. -/
public abbrev Outside (Ω : Type) := ((Ω × Bytes × Bytes) × Bytes) × Bytes

@[expose] public def outside (offset width : Nat) (x : Draw Ω) : Outside Ω :=
  (((project x, x.2), (reserve x).take offset), ((reserve x).drop offset).drop width)

@[expose] public def slice (offset width : Nat) (x : Draw Ω) : Bytes :=
  ((reserve x).drop offset).take width

@[expose] public def reserveChallenge {l : Limits} (offset width : Nat)
    (fit : offset + width ≤ n) (choose : Outside Ω → EligiblePlayer l) :
    Oracle.Challenge (law base q n) l width :=
  ((reserve_split base q n).interval offset width fit).challenge choose

public theorem reserve_event {l : Limits} (offset width : Nat)
    (fit : offset + width ≤ n) (choose : Outside Ω → EligiblePlayer l)
    (test : Oracle.Player → Bytes → Prop) (x : Draw Ω) :
    (reserveChallenge base q n offset width fit choose).event test x ↔
      test (choose (outside offset width x)).val (slice offset width x) := Iff.rfl

end TlsAuthentication.Foundations.Origins.SessionProduct
