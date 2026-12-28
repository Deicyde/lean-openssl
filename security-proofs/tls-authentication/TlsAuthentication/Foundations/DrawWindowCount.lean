module

public import TlsAuthentication.Foundations.DrawWindowBound
public import TlsAuthentication.Foundations.ServiceMassSession
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.DrawDictionaryFlight

/-!
# Counting the distinct windows of supported captures

The set is fixed before the generator game. For each surviving event we
only need one interval meeting the two numerical tests, at any position.
-/

namespace TlsAuthentication.Foundations.Generator.Window
open Targets Composition Circuit Experiment Spec.TlsConn Origins Authority.Lookup
open Targets.Recorder (instrument actual)
open Dictionary (Hit nonce)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {width start n : Nat} {a : d.Attacker}
  {e : Advantages} {T : Dictionary.Predicate}

@[expose] public noncomputable def observed (d : Deployment Ω S) (q : Resources)
    (a : d.Attacker) (T : Dictionary.Predicate) (start n : Nat) : List Bytes :=
  ServiceMass.hits d.law (fun u => part start n (nonce d a u)) (Hit d q a T)

public theorem observed_cover (env : Conditional.Environment d plan en q)
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (inside : start+n ≤ 32)
    (cost : charge width n (observed d q a T start n).length ≤ q.work)
    (small : ((observed d q a T start n).length : Rat) ≤ e.hash * 256^n) :
    Counted d plan en q e (instrument actual) a T (e.generator + 2 * e.hash) := by
  refine counted env layout inside ?_ cost small ?_
  · intro t ht
    obtain ⟨u,hu,rfl,h⟩ := (ServiceMass.mem_hits _ _ _ _).mp ht
    have len := (Dictionary.represented env hu h).2
    exact List.length_take_of_le (by rw [List.length_drop]; omega)
  · intro u hu meter v run ok fresh last t b w cap hit
    have name := Dictionary.chosen env hu (a := a) (bs := firstRandom b)
      ⟨v,last,t,b,w,run,cap,rfl⟩
    exact (ServiceMass.mem_hits _ _ _ _).mpr
      ⟨u,hu,congrArg (part start n) name,meter,v,run,ok,fresh,last,t,b,w,cap,hit⟩

public theorem monotone {i j k m : Nat} (hw : i ≤ j) (hk : k ≤ m) :
    charge i n k ≤ charge j n m := by
  have le : gatesUsed n k ≤ gatesUsed n m :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hk)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hk) _))
  exact Nat.add_le_add_left (addressCost_mono (Nat.mul_le_mul_left 2 le)
    (Nat.add_le_add_right (Nat.add_le_add le hw) _)) _

public theorem price13 :
    charge (10*Calibration.resources.endpoint + 3) 13 (2^40) ≤ Calibration.resources.work ∧
      ((2^40 : Nat) : Rat) ≤ Calibration.errors.hash * 256^13 := by decide +kernel

public theorem many (env : Conditional.Environment d plan en Calibration.resources)
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (outside : ¬ Counted d plan en Calibration.resources Calibration.errors (instrument actual)
      a T (Calibration.errors.generator + 2 * Calibration.errors.hash))
    (inside : start+13 ≤ 32) :
    2^40 < (observed d Calibration.resources a T start 13).length := by
  apply Nat.lt_of_not_ge
  intro few
  obtain ⟨u,hu⟩ := d.law.exists_support
  have size := Probe.width_bound env.cost (plan := plan) (en := en) hu
  rw [layout u hu] at size
  exact outside (observed_cover env layout inside (Nat.le_trans (monotone size few) price13.1)
    (Rat.le_trans (Rat.natCast_le_natCast.mpr few) price13.2))

end TlsAuthentication.Foundations.Generator.Window
