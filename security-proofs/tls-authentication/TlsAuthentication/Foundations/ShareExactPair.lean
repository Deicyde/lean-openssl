module

public import TlsAuthentication.Foundations.SessionProductSlice
import all TlsAuthentication.Witness.Uniform

/-!
# Joining independently sampled challenge intervals

Both samples may include their own auxiliary information. Independence
of the challenge from the pair of observations follows from the two
component factorizations, without conditioning on positive advice cells.
-/
namespace TlsAuthentication.Foundations.Origins.ShareExact
open Targets Composition Witness SessionProduct

variable {Ω Ξ Ψ A B : Type} {d : Law Ω} {e : Law Ξ} {w : Law Ψ}
  {a : Ω → A} {b : Ξ → B} {u : Ω → Bytes} {v : Ξ → Bytes} {m n : Nat}

private theorem interchange (x y z t : Rat) :
    (x * y) * (z * t) = (x * z) * (y * t) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc y, Rat.mul_comm y z, Rat.mul_assoc z, Rat.mul_assoc]

private theorem combine (l : Split d a u m) (r : Split e b v n)
    (left : Ψ → Ω) (right : Ψ → Ξ)
    (support : ∀ x, w.support x → d.support (left x) ∧ e.support (right x))
    (factor : ∀ (P : Ω → Prop) (Q : Ξ → Prop),
      w.probability (fun z => P (left z) ∧ Q (right z)) = d.probability P * e.probability Q) :
    Split w (fun z => (a (left z), b (right z))) (fun z => u (left z) ++ v (right z)) (m+n) := by
  have cut (x : Ψ) (hx : w.support x) (bs : Bytes) :
      (u (left x) ++ v (right x) = bs) ↔
        u (left x) = bs.take m ∧ v (right x) = bs.drop m := by
    constructor
    · rintro rfl
      have len := l.uniform.1 _ (support x hx).1
      rw [← len, List.take_left, List.drop_left]
      exact ⟨rfl,rfl⟩
    · rintro ⟨f,g⟩
      rw [f,g,List.take_append_drop]
  have pair (bs : Bytes) :
      w.probability (fun x => u (left x) ++ v (right x) = bs) =
      d.probability (fun x => u x = bs.take m) * e.probability (fun y => v y = bs.drop m) := by
    exact (w.probability_congr (fun x hx => cut x hx bs)).trans
      (factor (fun x => u x = bs.take m) (fun y => v y = bs.drop m))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    rw [List.length_append, l.uniform.1 _ (support x hx).1, r.uniform.1 _ (support x hx).2]
  · intro bs len
    rw [pair, pow_append, Rat.mul_comm ((256 : Rat)^n), interchange,
      l.uniform.2 _ (by rw [List.length_take,len]; omega),
      r.uniform.2 _ (by rw [List.length_drop,len]; omega), Rat.one_mul]
  · rintro ⟨p,q⟩ bs
    simp only [Prod.mk.injEq]
    rw [pair, factor (fun x => a x = p) (fun y => b y = q)]
    have cells := factor (fun x => a x = p ∧ u x = bs.take m)
      (fun y => b y = q ∧ v y = bs.drop m)
    rw [l.joint, r.joint, interchange] at cells
    refine Eq.trans ?_ cells
    apply Law.probability_congr
    intro x hx
    rw [cut x hx]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

public theorem append (l : Split d a u m) (r : Split e b v n) :
    Split (tensor d e) (fun z => (a z.1,b z.2)) (fun z => u z.1 ++ v z.2) (m+n) :=
  combine l r Prod.fst Prod.snd (fun z => (tensor_support _ _ z).mp) (tensor_probability _ _)

public theorem prepend (l : Split d a u m) (r : Split e b v n) :
    Split (tensor d e) (fun z => (b z.2,a z.1)) (fun z => v z.2 ++ u z.1) (n+m) := by
  refine combine r l Prod.snd Prod.fst (fun z hz => ((tensor_support _ _ z).mp hz).symm) ?_
  intro P Q
  rw [Rat.mul_comm, ← tensor_probability _ _ Q P]
  exact Law.probability_congr _ (fun _ _ => and_comm)

public theorem change_tape {v : Ω → Bytes} (s : Split d a u m)
    (same : ∀ x, d.support x → u x = v x) : Split d a v m := by
  refine ⟨uniform_congr s.uniform same, ?_⟩
  intro p bs
  rw [d.probability_congr (P := fun x => a x = p ∧ v x = bs)
    (Q := fun x => a x = p ∧ u x = bs) (by intro x hx; rw [same x hx]),
    d.probability_congr (P := fun x => v x = bs)
      (Q := fun x => u x = bs) (by intro x hx; rw [same x hx])]
  exact s.joint p bs

end TlsAuthentication.Foundations.Origins.ShareExact
