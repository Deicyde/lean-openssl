module

public import TlsAuthentication.Foundations.Randomness
import TlsAuthentication.Witness.Dispersion

/-!
# Enrollment is independent of the bounded operational randomness

First split the joint uniform byte string at the enrollment width. Then use
the host law on the enrollment and the service tape together. This argument
requires neither injectivity of key generation nor positive probability of a
specified cell. It makes no claim about host replies outside the finite grid.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Witness

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

/-- All random bytes covered by the host assumption, including the setup part. -/
@[expose] public def hostGrid (d : Deployment Ω S) (ω : Ω) :
    Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8 :=
  fun i j => d.host ω i.val .randomByte j.val

namespace IndependentCoins

private theorem transfer (h : IndependentCoins d plan en) (P : Bytes → Bytes → Prop) :
    d.law.probability (fun ω => P (en.seed ω) (serviceTape d plan ω)) =
      (tensor (bytes en.width) (bytes (plan.slots * (96 + en.signWidth)))).probability
        (fun x => P x.1 x.2) := by
  have eq := uniform_probability h.joint
    (concat_uniform en.width (plan.slots * (96 + en.signWidth)))
    (fun bs => P (bs.take en.width) (bs.drop en.width))
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Law.probability_congr
    intro ω hw
    rw [← h.seedLength ω hw, List.take_left, List.drop_left]
  · apply Law.probability_congr
    intro x hw
    have len := (bytes_support _ _).mp ((tensor_support _ _ _).mp hw).1
    rw [← len, List.take_left, List.drop_left]

/-- The complete service tape is independent of every enrollment event. -/
public theorem seed_service (h : IndependentCoins d plan en) (P Q : Bytes → Prop) :
    d.law.probability (fun ω => P (en.seed ω) ∧ Q (serviceTape d plan ω)) =
      d.law.probability (fun ω => P (en.seed ω)) *
      d.law.probability (fun ω => Q (serviceTape d plan ω)) := by
  rw [transfer h (fun a b => P a ∧ Q b), transfer h (fun a _ => P a),
    transfer h (fun _ b => Q b), tensor_probability _ _ P Q, tensor_left _ _ P,
    tensor_right _ _ Q]

private theorem host_cell (h : IndependentCoins d plan en)
    (P : Bytes → Bytes → Prop)
    (g : Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8) :
    d.law.probability (fun ω => P (en.seed ω) (serviceTape d plan ω) ∧ hostGrid d ω = g) *
        (256 : Rat) ^ ((d.limits.rounds + 1) * d.limits.bytesPerPart) =
      d.law.probability (fun ω => P (en.seed ω) (serviceTape d plan ω)) := by
  let tape := fun (s : S) => (List.range plan.slots).flatMap fun i =>
    d.server.ephemeral s i ++ plan.signCoins s i
  refine Eq.trans ?_ (h.host g (fun seed s => P seed (tape s)))
  apply congrArg (· * _)
  apply Law.probability_congr
  intro ω _
  exact and_congr Iff.rfl
    ⟨fun eq i j => congrFun (congrFun eq i) j, fun eq => funext fun i => funext (eq i)⟩

/-- Factor any enrollment event against a service event and a prescribed
finite random-byte grid. -/
public theorem seed_service_host (h : IndependentCoins d plan en)
    (P Q : Bytes → Prop) (g : Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8) :
    d.law.probability (fun ω => P (en.seed ω) ∧ Q (serviceTape d plan ω) ∧ hostGrid d ω = g) =
      d.law.probability (fun ω => P (en.seed ω)) *
        d.law.probability (fun ω => Q (serviceTape d plan ω) ∧ hostGrid d ω = g) := by
  let k := (d.limits.rounds + 1) * d.limits.bytesPerPart
  have nz := (Rat.lt_iff_le_and_ne.mp (Rat.pow_pos (n := k) (by decide : (0 : Rat) < 256))).2.symm
  have eq := (host_cell h (fun a b => P a ∧ Q b) g).trans (seed_service h P Q)
  rw [← host_cell h (fun _ b => Q b) g, ← Rat.mul_assoc] at eq
  have cancel := congrArg (· / (256 : Rat)^k) eq
  rw [Rat.mul_div_cancel nz, Rat.mul_div_cancel nz] at cancel
  simpa only [and_assoc] using cancel

/-- Exact cell factorization for use with the finite law partition lemma. -/
public theorem seed_grid (h : IndependentCoins d plan en)
    (a : Bytes) (b : Bytes × (Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8)) :
    d.law.probability (fun ω => en.seed ω = a ∧ (serviceTape d plan ω, hostGrid d ω) = b) =
      d.law.probability (fun ω => en.seed ω = a) *
        d.law.probability (fun ω => (serviceTape d plan ω, hostGrid d ω) = b) := by
  obtain ⟨bs, g⟩ := b
  simpa only [Prod.mk.injEq] using seed_service_host h (· = a) (· = bs) g

end IndependentCoins
end TlsAuthentication.Foundations
