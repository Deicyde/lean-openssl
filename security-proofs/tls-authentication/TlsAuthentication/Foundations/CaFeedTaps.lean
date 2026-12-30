module

public import TlsAuthentication.Foundations.CaFeedRead
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.CaExactWires

/-! # Reading the CA input, network registers and emitted directive together

Register addresses are chosen independently of the CA sample. For a
directive bit the proof must show that the bit was actually emitted.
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

public inductive Tap where
  | challenge (index : Nat)
  | network (index : Nat)
  | directive (index : Nat)

@[expose] public def Tap.address (round : Round) (choose : Cost.Code) (w id k : Nat) : Tap → Nat
  | .challenge j => (routeCode round choose w id k).gates.length + (j+2)
  | .network j => choose.gates.length + 2 +
    Exact.atGate ((publicPins 0 w).map (·+2)) round.code.length j
  | .directive j => outPin (routeCode round choose w id k) j

@[expose] public def Tap.value (round : Round) (data : Bits) (p : PublicInput)
    (choice : Service.Directive) : Tap → Option Bool
  | .challenge j => some (wire data j)
  | .network j => some (wire (gates (initialBits p) round.code) j)
  | .directive j => (Cost.directive choice)[j]?

public theorem network_pin (width : (initialBits (d.publicInput u)).length = w) (j : Nat) :
    wire (gates (authorityInput d.game en.book u) (routeCode round choose w id k).gates)
      (Tap.address round choose w id k (.network j)) =
      wire (gates (initialBits (d.publicInput u)) round.code) j := by
  subst w
  unfold routeCode Tap.address
  rw [stack_preserve]
  unfold packetCode
  rw [show round.code.length = (roundCode round).gates.length from rfl,stack_wire]
  rw [authorityInput,List.append_assoc]
  change wire (gates ((publicPins ([] : Code).length (initialBits (d.publicInput u)).length).map
    (wire (gates (initialBits (d.publicInput u) ++ _) []))) _) _ = _
  rw [public_pins]
  rfl

public theorem tap_value {choice : Service.Directive} {b : Bool} {t : Tap}
    (width : (initialBits (d.publicInput u)).length = w)
    (hit : (routeCode round choose w id k).eval (authorityInput d.game en.book u) =
      Cost.directive choice)
    (recorded : t.value round (authorityInput d.game en.book u) (d.publicInput u) choice = some b) :
    wire (gates (authorityInput d.game en.book u) (routeCode round choose w id k).gates)
      (t.address round choose w id k) = b := by
  cases t with
  | challenge j =>
    exact (Lookup.wire_after _ _ (j+2)).trans (Option.some.inj recorded)
  | network j => exact (network_pin width j).trans (Option.some.inj recorded)
  | directive j =>
    apply output_bit
    rw [hit]
    exact recorded

end TlsAuthentication.Foundations.Authority.Machine
