module

public import TlsAuthentication.Foundations.DrawSuffixGame
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.ShareCasesLaw
import TlsAuthentication.Witness.Dispersion
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.Lookup

/-! # Window bounds without any enrollment length hypothesis -/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Circuit Composition Experiment Spec.TlsConn Origins Authority.Lookup
open Origins.TranscriptReplay (joint)
open Window (part observed gatesUsed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat} {start n : Nat} {xs : List Bytes}
  {a : d.Attacker} {T : Dictionary.Predicate}

private theorem test {bs : Bytes} (len : bs.length = 32)
    (inside : start+n ≤ 32) (lengths : ∀ t ∈ xs, t.length = n) :
    Accept (Window.code 0 start n xs) bs ↔ part start n bs ∈ xs := by
  rw [← Window.accepts (aux := []) (width := 0) rfl len inside lengths]
  change _ ↔ readNat (gates (true :: octets bs) (Window.code 0 start n xs)) [0,0,0] % 2 = 1
  simp only [Accept,readNat,List.foldr_cons,List.foldr_nil]
  cases wire (gates (true :: octets bs) (Window.code 0 start n xs)) 0 <;> decide

public theorem probability (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε) (a : d.Attacker)
    (inside : start+n ≤ 32) (lengths : ∀ t ∈ xs, t.length = n)
    (room : charge q.endpoint (gatesUsed n xs.length) ≤ q.work) :
    d.law.probability (CapturedNonce d plan en a (fun _ bs => part start n bs ∈ xs)) ≤
      (xs.length : Rat) / 256^n + ε := by
  have size : (Window.code 0 start n xs).length = gatesUsed n xs.length := by
    rw [Window.code,rewire_length,network_length,Window.rows,List.length_map]
    rfl
  rw [← size] at room
  refine Rat.le_trans ?_ (Rat.le_trans (captured env gen a room) (Rat.add_le_add_right.mpr ?_))
  · apply Origins.event_le
    rintro u _ ⟨v,last,t,b,w,run,cap,yes⟩
    exact ⟨v,last,t,b,w,run,cap,(test (firstRandom_length cap) inside lengths).mpr yes⟩
  have uniform := ((ShareCases.constant (nonce_uniform d.law (q.draws-32))).interval start n inside).uniform
  have count : (joint d q).probability (fun x => part start n x.2.1 ∈ xs) ≤
      (xs.length : Rat) / 256^n := by
    have pos := Rat.pow_pos (n := n) (by decide : (0 : Rat) < 256)
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp pos).2.symm]
    exact Witness.uniform_cover uniform (· ∈ xs) xs (fun _ _ h => h)
  refine Rat.le_trans ?_ count
  apply Origins.event_le
  intro x hx
  exact (test ((trial_support _ _ _).mp hx).2.1 inside lengths).mp

public theorem observed_bound (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (inside : start+n ≤ 32)
    (room : charge q.endpoint (gatesUsed n (observed d q a T start n).length) ≤ q.work) :
    d.law.probability (Dictionary.Hit d q a T) ≤
      ((observed d q a T start n).length : Rat) / 256^n + ε := by
  refine Rat.le_trans ?_ (probability env gen a inside ?_ room)
  · apply Origins.event_le
    intro u hu hit
    obtain ⟨⟨v,last,t,b,w,run,cap,eq⟩,_⟩ := Dictionary.represented env hu hit
    refine ⟨v,last,t,b,w,run,cap,?_⟩
    rw [eq]
    exact (ServiceMass.mem_hits _ _ _ _).mpr ⟨u,hu,rfl,hit⟩
  · intro t ht
    obtain ⟨u,hu,rfl,h⟩ := (ServiceMass.mem_hits _ _ _ _).mp ht
    have len := (Dictionary.represented env hu h).2
    exact List.length_take_of_le (by rw [List.length_drop]; omega)

public theorem price13 :
    charge Calibration.resources.endpoint (gatesUsed 13 (2^40)) ≤ Calibration.resources.work :=
  by decide +kernel


public theorem many (env : Conditional.Environment d plan en Calibration.resources)
    (gen : GeneratorSecurity d plan en Calibration.resources.generator Calibration.errors.generator)
    (high : Calibration.errors.generator + Calibration.errors.hash <
      d.law.probability (Dictionary.Hit d Calibration.resources a T))
    (inside : start+13 ≤ 32) :
    2^40 < (observed d Calibration.resources a T start 13).length := by
  apply Nat.lt_of_not_ge
  intro few
  have le : gatesUsed 13 (observed d Calibration.resources a T start 13).length ≤
      gatesUsed 13 (2^40) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ few)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 few) _))
  have paid := observed_bound env gen inside (Nat.le_trans (charge_mono _ le) price13)
  have upper := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
    (by decide +kernel : 0 ≤ ((256:Rat)^13)⁻¹)
  rw [Rat.div_def] at paid
  exact Rat.not_le.mpr high (Rat.le_trans paid
    (Rat.le_trans (Rat.add_le_add_right.mpr upper) (by decide +kernel)))

end TlsAuthentication.Foundations.Generator.Suffix
