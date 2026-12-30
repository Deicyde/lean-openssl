module

public import TlsAuthentication.Foundations.DrawSuffixWindow
public import TlsAuthentication.Foundations.TranscriptExcess
public import TlsAuthentication.Foundations.SessionCutPriceCalibrated
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.SessionUnion

/-! # Probability remaining after an arbitrary charged nonce test -/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Circuit Composition Experiment Spec.TlsConn Origins Authority.Lookup
open Origins.TranscriptReplay (joint)
open Dictionary (Hit nonce)
open Window (part observed gatesUsed)
open Calibration (resources errors)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε b : Rat} {start : Nat}
  {a : d.Attacker} {T : Dictionary.Predicate}

public theorem remainder (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    {code : Code} (room : charge q.endpoint code.length ≤ q.work)
    (a : d.Attacker) (T : Dictionary.Predicate) :
    d.law.probability (Hit d q a T) ≤
      (joint d q).probability (fun x => Accept code x.2.1) + ε +
      d.law.probability (fun u => Hit d q a T u ∧ ¬ Accept code (nonce d a u)) := by
  refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.add_le_add_right.mpr
    (captured env gen a room))
  intro u hu outside hit
  obtain ⟨⟨v,last,t,b,w,run,cap,eq⟩,_⟩ := Dictionary.represented env hu hit
  exact ⟨v,last,t,b,w,run,cap,eq.symm ▸ Classical.byContradiction
    (fun miss => outside ⟨hit,miss⟩)⟩

/-- The estimate holds for an arbitrary list, even one chosen to cover
the most probable values for this attacker. -/
public theorem tail13 (env : Conditional.Environment d plan en resources)
    (gen : GeneratorSecurity d plan en resources.generator errors.generator)
    (high : errors.generator + 2*errors.hash < d.law.probability (Hit d resources a T))
    (inside : start+13 ≤ 32) (xs : List Bytes) (few : xs.length ≤ 2^40)
    (valid : ∀ x ∈ xs, x.length = 13) :
    errors.hash < d.law.probability (fun u => Hit d resources a T u ∧
      part start 13 (nonce d a u) ∉ xs) := by
  have le : gatesUsed 13 xs.length ≤ gatesUsed 13 (2^40) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ few)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 few) _))
  have paid := probability env gen a inside valid (Nat.le_trans (charge_mono _ le) price13)
  have upper := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
    (by decide +kernel : 0 ≤ ((256:Rat)^13)⁻¹)
  rw [Rat.div_def] at paid
  apply Rat.not_le.mp
  intro low
  apply Rat.not_le.mpr high
  refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.le_trans
    (Rat.add_le_add_right.mpr (Rat.le_trans paid (Rat.add_le_add_right.mpr upper)))
    (Rat.le_trans (Rat.add_le_add_left.mpr low) (by decide +kernel)))
  intro u hu outside hit
  obtain ⟨⟨v,last,t,b,w,run,cap,eq⟩,_⟩ := Dictionary.represented env hu hit
  refine ⟨v,last,t,b,w,run,cap,?_⟩
  rw [eq]
  exact Classical.byContradiction (fun miss => outside ⟨hit,miss⟩)

public theorem transcript_windows (env : Conditional.Environment d plan en resources)
    (gen : GeneratorSecurity d plan en resources.generator errors.generator)
    (x : TranscriptReplay.Excess d plan en resources errors a)
    (inside : start+13 ≤ 32) :
    2^40 < (observed d resources a SignedOmission start 13).length := by
  refine many env gen (Rat.not_le.mp (fun h => Rat.not_le.mpr x.mass
    (Rat.le_trans h (by decide +kernel)))) inside

public theorem session_windows (env : Conditional.Environment d plan en resources)
    (gen : GeneratorSecurity d plan en resources.generator errors.generator)
    (x : ServiceMass.Excess d plan en resources errors a) (inside : start+13 ≤ 32) :
    2^40 < (observed d resources a Divergence start 13).length := by
  refine many env gen (Rat.not_le.mp (fun h => Rat.not_le.mpr x.underMeter
    (Rat.le_trans h (Rat.le_trans (by decide +kernel) (SessionCut.cost_minimum _ _))))) inside

end TlsAuthentication.Foundations.Generator.Suffix
