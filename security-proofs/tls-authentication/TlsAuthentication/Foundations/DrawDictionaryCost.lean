module

public import TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.GeneratorMatchWire

/-! # Two scalar checks for a sparse set of exceptional inputs -/

namespace TlsAuthentication.Foundations.Generator.Dictionary
open Targets Composition Experiment Circuit Spec.TlsConn Origins Authority.Lookup
open Targets.Recorder (instrument actual)
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {T : Predicate} {e : Advantages}

private def Last (input : Bits) (bs : Bytes) : Prop :=
  bs.length = 32 ∧ ∃ front : Bits, input = front ++ true :: octets bs

private noncomputable def recover (input : Bits) : Bytes :=
  if h : ∃ bs, Last input bs then h.choose else []

private theorem recover_eq (front : Bits) (bs : Bytes) (len : bs.length = 32) :
    recover (front ++ true :: octets bs) = bs := by
  have yes : ∃ out, Last (front ++ true :: octets bs) out := ⟨bs,len,front,rfl⟩
  rw [recover,dite_eq_left yes]
  obtain ⟨length,_,eq⟩ := yes.choose_spec
  have same := List.append_inj_right' eq (by
    rw [List.length_cons,List.length_cons,Match.length32 _ len,Match.length32 _ length])
  exact nonce_eq (by rw [← same]; intro; rfl)

public theorem paid (env : Conditional.Environment d plan en q)
    (few : ((inputs d plan en q a T).length : Rat) ≤ e.hash * 256^32) (ω : Ω) :
    TwoSlices (q.limits 1) e.hash (Possible d plan q a T ω) := by
  apply TwoSlices.one
  refine .inl ⟨(inputs d plan en q a T).map recover,by rwa [List.length_map],?_⟩
  rintro bs len ⟨u,hu,hit,_,_,_,occurs⟩
  have key := chosen env hu occurs
  refine List.mem_map.mpr ⟨Probe.aux d plan en u ++ true :: octets bs,?_,recover_eq _ bs len⟩
  exact (Oracle.Packed.mem_keys _ _ _).mpr ⟨u,hu,by rw [key],hit⟩

public theorem sparse (env : Conditional.Environment d plan en q)
    (fits : price q (inputs d plan en q a T).length ≤ q.work)
    (few : ((inputs d plan en q a T).length : Rat) ≤ e.hash * 256^32) :
    Counted d plan en q e (instrument actual) a T (e.generator + 2 * e.hash) :=
  counted env fits (fun ω _ => paid env few ω)

public theorem monotone {m n : Nat} (h : m ≤ n) : price q m ≤ price q n := by
  have step : stride m ≤ stride n := Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _
  have count := Nat.add_le_add (Nat.mul_le_mul_left (stride (width q)) h)
    (Nat.mul_le_mul_right 1 step)
  exact Nat.add_le_add_left (addressCost_mono (Nat.mul_le_mul_left 2 count)
    (Nat.add_le_add_right (Nat.add_le_add_right count _) _)) _

/-- The coarse width uses the full endpoint cap, even if every actual
input is much shorter. This threshold is specific to this encoder. -/
public theorem calibrated_price : price Calibration.resources 11 ≤ Calibration.resources.work ∧
    Calibration.resources.work < price Calibration.resources 12 := by decide +kernel

public theorem calibrated (env : Conditional.Environment d plan en Calibration.resources)
    (few : (inputs d plan en Calibration.resources a T).length ≤ 11) :
    Counted d plan en Calibration.resources Calibration.errors (instrument actual) a T
      (Calibration.errors.generator + 2 * Calibration.errors.hash) :=
  sparse env (Nat.le_trans (monotone few) calibrated_price.1)
    (Rat.le_trans (Rat.natCast_le_natCast.mpr few)
      (by decide +kernel : ((11 : Nat) : Rat) ≤ Calibration.errors.hash * 256^32))

end TlsAuthentication.Foundations.Generator.Dictionary
