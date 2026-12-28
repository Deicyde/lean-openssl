module

public import TlsAuthentication.Foundations.IndepSignSplit

/-!
# Independence for selection of a signing-game player

Fixing the service's ephemeral tape and the bounded host grid leaves the
joint law of enrollment and all ordered signing tapes unchanged. The grid
includes the setup part and only the random-byte operation.
-/

namespace TlsAuthentication.Foundations
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

/-- Concatenation of every 96-byte ephemeral block in slot order. -/
@[expose] public def ephemeralTape (d : Deployment Ω S) (plan : ServicePlan S) (ω : Ω) : Bytes :=
  (List.range plan.slots).flatMap (d.server.ephemeral (d.initial ω))

/-- One signing tape per in-range slot, including every empty tape. -/
@[expose] public def signingTapes (d : Deployment Ω S) (plan : ServicePlan S) (ω : Ω) : List Bytes :=
  (List.range plan.slots).map (plan.signCoins (d.initial ω))

namespace IndependentCoins

/-- The ordered list of signing tapes remains jointly independent with
enrollment from the actual concatenation of the ephemeral blocks. -/
public theorem sign_ephemeral (h : IndependentCoins d plan en)
    (P : Bytes × List Bytes → Prop) (Q : Bytes → Prop) :
    d.law.probability (fun ω => P (en.seed ω, signingTapes d plan ω) ∧ Q (ephemeralTape d plan ω)) =
      d.law.probability (fun ω => P (en.seed ω, signingTapes d plan ω)) *
        d.law.probability (fun ω => Q (ephemeralTape d plan ω)) :=
  columns (e := fun ω => d.server.ephemeral (d.initial ω))
    (s := fun ω => plan.signCoins (d.initial ω)) h.seedLength h.lengths h.joint P Q

private theorem host_given (h : IndependentCoins d plan en) (E : Bytes → S → Prop)
    (g : Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8) :
    d.law.probability (fun ω => E (en.seed ω) (d.initial ω) ∧ hostGrid d ω = g) *
        (256 : Rat) ^ ((d.limits.rounds + 1) * d.limits.bytesPerPart) =
      d.law.probability (fun ω => E (en.seed ω) (d.initial ω)) := by
  refine Eq.trans ?_ (h.host g E)
  apply congrArg (· * _)
  apply Law.probability_congr
  intro ω _
  exact and_congr Iff.rfl
    ⟨fun eq i j => congrFun (congrFun eq i) j, fun eq => funext fun i => funext (eq i)⟩

/-- The host hypothesis factors even after imposing both column events. -/
public theorem sign_ephemeral_host (h : IndependentCoins d plan en)
    (P : Bytes × List Bytes → Prop) (Q : Bytes → Prop)
    (g : Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8) :
    d.law.probability (fun ω => P (en.seed ω, signingTapes d plan ω) ∧
      Q (ephemeralTape d plan ω) ∧ hostGrid d ω = g) =
      d.law.probability (fun ω => P (en.seed ω, signingTapes d plan ω)) *
        d.law.probability (fun ω => Q (ephemeralTape d plan ω) ∧ hostGrid d ω = g) := by
  let k := (d.limits.rounds + 1) * d.limits.bytesPerPart
  have nz := (Rat.lt_iff_le_and_ne.mp (Rat.pow_pos (n := k) (by decide : (0 : Rat) < 256))).2.symm
  let A := fun seed (s : S) => P (seed, (List.range plan.slots).map (plan.signCoins s))
  let B := fun (s : S) => Q ((List.range plan.slots).flatMap (d.server.ephemeral s))
  have eq := (host_given h (fun a s => A a s ∧ B s) g).trans (sign_ephemeral h P Q)
  have rhs : d.law.probability (fun ω => Q (ephemeralTape d plan ω) ∧ hostGrid d ω = g) *
      (256 : Rat)^k = d.law.probability (fun ω => Q (ephemeralTape d plan ω)) :=
    host_given h (fun _ s => B s) g
  rw [← rhs, ← Rat.mul_assoc] at eq
  have cancel := congrArg (· / (256 : Rat)^k) eq
  rw [Rat.mul_div_cancel nz, Rat.mul_div_cancel nz] at cancel
  simpa only [and_assoc, A, B, signingTapes, ephemeralTape] using cancel

/-- Pointwise independence in the orientation used by the selection bound. -/
public theorem sign_grid (h : IndependentCoins d plan en)
    (a : Bytes × (Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8))
    (b : Bytes × List Bytes) :
    d.law.probability (fun ω => (ephemeralTape d plan ω, hostGrid d ω) = a ∧
      (en.seed ω, signingTapes d plan ω) = b) =
    d.law.probability (fun ω => (ephemeralTape d plan ω, hostGrid d ω) = a) *
      d.law.probability (fun ω => (en.seed ω, signingTapes d plan ω) = b) := by
  obtain ⟨bs, g⟩ := a
  rw [Rat.mul_comm]
  refine Eq.trans ?_ (Eq.trans (sign_ephemeral_host h (· = b) (· = bs) g) ?_)
  · apply Law.probability_congr
    intro ω _
    rw [Prod.mk.injEq, and_comm]
  · simp only [Prod.mk.injEq]

end IndependentCoins
end TlsAuthentication.Foundations
