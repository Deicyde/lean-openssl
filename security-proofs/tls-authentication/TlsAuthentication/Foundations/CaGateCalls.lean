module

public import TlsAuthentication.Foundations.CaGateCharge
public import TlsAuthentication.Foundations.CaGateFields
public import TlsAuthentication.Foundations.CaGatePorts
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Accounting for several calls in one CA answer

A fragment either supplies ordinary gates or calls a previously priced
circuit with wires from the current registers. The bound is on the whole
program. No intermediate output packet is charged or read.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open BitsTest
open Cut (binAt)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {codes : Components}
  {r : Recorder} {i depth base count : Nat} {e : Advantages}
  {L : Layout d plan q a z} {P : Ω → Prop}
open Packet.Fragments (fee)
open Lookup (Code)
variable {n width : Nat} {A : Type} {input : A → Bits} {ans : A → Bytes}
  {first : Code}

public inductive Fragment where
  | gates (program : Code)
  | call (c : Cost.Code) (pins : List Nat)

@[expose] public def Fragment.calls : Fragment → Nat
  | .gates _ => 0
  | .call _ _ => 1

@[expose] public def Fragment.extra : Fragment → Nat
  | .gates program => fee program
  | .call _ _ => 0

@[expose] public def Fragment.valid (n : Nat) : Fragment → Prop
  | .gates _ => True
  | .call c pins => c.size ≤ n ∧ ∀ i ∈ pins, i ≤ 6*n

@[expose] public def Fragment.attach (first : Code) : Fragment → Code
  | .gates program => first ++ program
  | .call c pins => (stack first c pins).gates

@[expose] public def assembleCalls (steps : List Fragment) : Code :=
  steps.foldl Fragment.attach []

@[expose] public def callCount (steps : List Fragment) := (steps.map Fragment.calls).sum
@[expose] public def extraCost (steps : List Fragment) := (steps.map Fragment.extra).sum

variable {steps : List Fragment}

private theorem assembly_price (low : 2^24 ≤ n)
    (ok : ∀ f ∈ steps, Fragment.valid n f)
    (bound : 6*first.length + extraCost steps + (n+12)*callCount steps ≤ 36*n) :
    8 * fee (steps.foldl Fragment.attach first) ≤
      8 * fee first + 8 * extraCost steps + 25*n*callCount steps := by
  induction steps generalizing first with
  | nil =>
    simp only [List.foldl_nil,extraCost,callCount,List.map_nil,List.sum_nil]
    omega
  | cons f fs ih =>
    have here := ok f List.mem_cons_self
    have later := fun (first : Code) => ih (first := first) (fun g hg => ok g (List.mem_cons_of_mem _ hg))
    cases f with
    | gates program =>
      have count := gate_count_fee program
      simp only [extraCost,callCount,List.map_cons,List.sum_cons,Fragment.extra,Fragment.calls,
        Nat.zero_add,List.foldl_cons,Fragment.attach] at bound later ⊢
      have sub := later (first ++ program) (by rw [List.length_append]; omega)
      rw [Packet.Fragments.fee_append] at sub
      omega
    | call c pins =>
      obtain ⟨size,hs⟩ := here
      simp only [extraCost,callCount,List.map_cons,List.sum_cons,Fragment.extra,Fragment.calls,
        Nat.zero_add,List.foldl_cons,Fragment.attach,Nat.mul_add,Nat.mul_one] at bound later ⊢
      have count := gate_count_fee c.gates
      have small := Nat.le_trans (gate_fee_le c) size
      have price := stack_fee (earlier := first) low size (by omega) hs
      have sub := later ((stack first c pins).gates) (by rw [stack_length]; omega)
      omega

public theorem calls_price (low : 2^24 ≤ n) (ok : ∀ f ∈ steps, Fragment.valid n f)
    (calls : callCount steps ≤ 16) (extra : extraCost steps ≤ 3*n) :
    fee (assembleCalls steps) ≤ 53*n := by
  have count := Nat.mul_le_mul_left (n+12) calls
  have price := assembly_price (first := []) low ok (by simp only [List.length_nil]; omega)
  have cells := Nat.mul_le_mul_left (25*n) calls
  rw [show fee [] = 0 from rfl] at price
  unfold assembleCalls
  omega

end TlsAuthentication.Foundations.Authority.Machine
