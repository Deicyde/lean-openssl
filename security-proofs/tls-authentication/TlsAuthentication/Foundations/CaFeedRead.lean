module

public import TlsAuthentication.Foundations.CaFeedRoute
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Adversary

/-! # Directly addressing the routing decision

An emitted bit of a length-limited program can be read using the static
output address. Its position must be in the actual result. Both bits of
the service instruction are present for all four possible directives.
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
  {first : Code} {p : PublicInput} {round : Round} {tail : Program}
  {u : Ω} {id k w : Nat} {rest : Bits} {packet : Bytes} {choose : Cost.Code}
  {pins : List Nat} {v : Observation}

@[expose] public def outPin (c : Cost.Code) (i : Nat) := c.out[i]?.getD 0

public theorem output_bit {c : Cost.Code} {data : Bits} {b : Bool}
    (known : (c.eval data)[i]? = some b) :
    wire (gates data c.gates) (outPin c i) = b := by
  unfold Cost.Code.eval at known
  dsimp only at known
  have len := (List.getElem?_eq_some_iff.mp known).choose
  rw [List.length_map,List.length_take] at len
  rw [List.getElem?_map,List.getElem?_take_of_lt (by omega)] at known
  unfold outPin
  cases present : c.out[i]? with
  | none => simp [present] at known
  | some j =>
    rw [present,Option.map_some] at known
    exact Option.some.inj known

@[expose] public def routeFlags : Service.Directive → Bool × Bool
  | .buffer => (false,false)
  | .reject => (false,true)
  | .retry _ _ => (true,false)
  | .issue _ => (true,true)

@[expose] public def flags (c : Cost.Code) (regs : Bits) :=
  (wire regs (outPin c 0), wire regs (outPin c 1))

public theorem flags_eq {c : Cost.Code} {data : Bits} {choice : Service.Directive}
    (exactBits : c.eval data = Cost.directive choice) :
    flags c (gates data c.gates) = routeFlags choice := by
  apply Prod.ext
  · apply output_bit
    rw [exactBits]
    cases choice <;> rfl
  · apply output_bit
    rw [exactBits]
    cases choice <;> rfl

end TlsAuthentication.Foundations.Authority.Machine
