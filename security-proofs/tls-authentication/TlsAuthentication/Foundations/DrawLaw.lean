module

public import TlsAuthentication.Foundations.IndepCoins
import all TlsAuthentication.Foundations.IndepSign
import all TlsAuthentication.Foundations.SignOrder
import all TlsAuthentication.Foundations.SignOrderMass

/-! # Relabeling host bytes at fixed enrollment and initial server state

Uniformity gives equal mass to any two grids in a fixed fiber. The
finite support of the actual law suffices to lift this to events, even
if the event on samples also observes data outside the grid.
-/

namespace TlsAuthentication.Foundations
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

public abbrev HostGrid (d : Deployment Ω S) :=
  Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8

namespace IndependentCoins

public theorem host_relabel_law (h : IndependentCoins d plan en)
    (f : Bytes → S → HostGrid d → HostGrid d)
    (inv : ∀ a s g, f a s (f a s g) = g)
    (R : Bytes → S → HostGrid d → Prop) :
    d.law.probability (fun u => R (en.seed u) (d.initial u)
      (f (en.seed u) (d.initial u) (hostGrid d u))) =
    d.law.probability (fun u => R (en.seed u) (d.initial u) (hostGrid d u)) := by
  let moved := fun u => (en.seed u,d.initial u,f (en.seed u) (d.initial u) (hostGrid d u))
  let orig := fun u => (en.seed u,d.initial u,hostGrid d u)
  refine Signatures.pointwise_eq (f := moved) (g := orig) ?_ (fun z => R z.1 z.2.1 z.2.2)
  rintro ⟨a,s,g⟩
  let E := fun b t => b = a ∧ t = s
  have left : d.law.probability (fun u => moved u = (a,s,g)) =
      d.law.probability (fun u => E (en.seed u) (d.initial u) ∧ hostGrid d u = f a s g) := by
    apply d.law.probability_congr
    intro u _
    simp only [moved,E,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,same⟩
      exact ⟨⟨rfl,rfl⟩,by rw [← same,inv]⟩
    · rintro ⟨⟨rfl,rfl⟩,same⟩
      exact ⟨rfl,rfl,by rw [same,inv]⟩
  have right : d.law.probability (fun u => orig u = (a,s,g)) =
      d.law.probability (fun u => E (en.seed u) (d.initial u) ∧ hostGrid d u = g) := by
    apply d.law.probability_congr
    intro u _
    simp only [orig,E,Prod.mk.injEq,and_assoc]
  rw [left,right]
  rw [Signatures.unscale ((h.host_given E (f a s g)).trans (h.host_given E g).symm)]
  exact Rat.le_refl

private theorem event_mono {P Q : Ω → Prop} (law : Law Ω)
    (step : ∀ u, law.support u → P u → Q u) : law.probability P ≤ law.probability Q := by
  simpa only [Law.probability_false,Rat.add_zero] using
    law.probability_le_add (P := P) (Q := Q) (Bad := fun _ => False)
      (fun u hu _ => step u hu)

public theorem host_relabel (h : IndependentCoins d plan en)
    (f : Bytes → S → HostGrid d → HostGrid d)
    (inv : ∀ a s g, f a s (f a s g) = g) {P Q : Ω → Prop}
    (step : ∀ u v, d.law.support u → d.law.support v → en.seed u = en.seed v →
      d.initial u = d.initial v →
      f (en.seed u) (d.initial u) (hostGrid d u) = hostGrid d v → P u → Q v) :
    d.law.probability P ≤ d.law.probability Q := by
  let R := fun a s g => ∃ u, d.law.support u ∧ en.seed u = a ∧ d.initial u = s ∧
    f (en.seed u) (d.initial u) (hostGrid d u) = g ∧ P u
  refine Rat.le_trans (event_mono (Q := fun v => R (en.seed v) (d.initial v)
    (f (en.seed v) (d.initial v) (hostGrid d v))) d.law
    (fun u hu hit => ⟨u,hu,rfl,rfl,rfl,hit⟩)) ?_
  rw [h.host_relabel_law f inv R]
  apply event_mono
  rintro v hv ⟨u,hu,seed,state,grid,hit⟩
  exact step u v hu hv seed state grid hit

end IndependentCoins
end TlsAuthentication.Foundations
