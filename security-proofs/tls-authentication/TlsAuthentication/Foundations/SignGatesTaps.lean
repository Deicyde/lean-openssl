module

public import TlsAuthentication.Foundations.SignGatesNeed
public import TlsAuthentication.Foundations.SignGatesCount
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Reading an earlier public component after any number of later calls -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

open Authority.Machine (Fragment assembleCalls stack stack_wire stack_preserve)
open Authority.Exact (atGate)

private theorem later_wires (suffix : List Fragment) (code : Code) (j : Nat) :
    ∃ k, ∀ bits, wire (gates bits (suffix.foldl Fragment.attach code)) k =
      wire (gates bits code) j := by
  induction suffix generalizing code j with
  | nil => exact ⟨j,fun _ => rfl⟩
  | cons step suffix ih =>
    cases step with
    | gates more =>
      obtain ⟨k,ok⟩ := ih (code ++ more) (more.length + j)
      refine ⟨k,fun bits => (ok bits).trans ?_⟩
      change wire (Authority.Lookup.run (false :: true :: bits) (code ++ more)) _ = _
      rw [run_append]
      exact wire_after (gates bits code) more j
    | call c pins =>
      obtain ⟨k,ok⟩ := ih (stack code c pins).gates (c.gates.length + 2 + j)
      exact ⟨k,fun bits => (ok bits).trans (stack_preserve code c pins bits j)⟩

/-- Addresses are fixed across the entire sample family. The selected value
is computed on the local input of that component, before any later calls. -/
public theorem component_wire (before suffix : List Fragment) (c : Cost.Code)
    (pins : List Nat) (j : Nat) :
    ∃ k, ∀ bits, wire (gates bits (assembleCalls (before ++ .call c pins :: suffix))) k =
      wire (gates (pins.map (wire (gates bits (assembleCalls before)))) c.gates) j := by
  obtain ⟨k,ok⟩ := later_wires suffix (stack (assembleCalls before) c pins).gates
    (atGate (pins.map (·+2)) c.gates.length j)
  refine ⟨k,fun bits => ?_⟩
  rw [assembleCalls,List.foldl_append,List.foldl_cons]
  exact (ok bits).trans (stack_wire _ _ _ _ _)

@[expose] public def Available (steps : List Fragment) (src : A → Bits) (bit : A → Bool) :=
  (∃ before suffix j, steps = before ++ suffix ∧
    ∀ x, bit x = wire (gates (src x) (assembleCalls before)) j) ∨
  (∃ before suffix c pins j, steps = before ++ .call c pins :: suffix ∧
    ∀ x, bit x = wire (gates (pins.map (wire (gates (src x) (assembleCalls before)))) c.gates) j)

public theorem Available.fixed {steps : List Fragment} {src : A → Bits} {bit : A → Bool}
    (h : Available steps src bit) :
    ∃ j, ∀ x, wire (gates (src x) (assembleCalls steps)) j = bit x := by
  rcases h with ⟨pre,post,j,rfl,ok⟩ | ⟨pre,post,c,pins,j,rfl,ok⟩
  · obtain ⟨k,hk⟩ := later_wires post (assembleCalls pre) j
    refine ⟨k,fun x => ?_⟩
    rw [assembleCalls,List.foldl_append]
    exact (hk _).trans (ok x).symm
  obtain ⟨k,hk⟩ := component_wire pre post c pins j
  exact ⟨k,fun x => (hk _).trans (ok x).symm⟩

@[expose] public def ReadsLocal (steps : List Fragment) (src : A → Bits) (want : A → Bool) :
    Nat → (A → Prop) → Prop
  | 0, check => ∀ u v, check u → check v → want u = want v
  | k+1, check => ∃ bit, Available steps src bit ∧
      ∀ b, ReadsLocal steps src want k (fun x => check x ∧ bit x = b)

public theorem ReadsLocal.reads {steps : List Fragment} {src : A → Bits} {want : A → Bool}
    {check : A → Prop} (read : ReadsLocal steps src want depth check) :
    BitsTest.Reads (fun u => gates (src u) (assembleCalls steps)) want depth check := by
  induction depth generalizing check with
  | zero => exact read
  | succ k ih =>
    obtain ⟨bit,ready,next⟩ := read
    obtain ⟨j,address⟩ := ready.fixed
    refine ⟨j,fun b => ih ?_⟩
    simp only [address]
    exact next b

end TlsAuthentication.Foundations.Signatures.Order.Observed
