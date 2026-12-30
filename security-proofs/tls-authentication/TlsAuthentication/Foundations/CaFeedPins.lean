module

public import TlsAuthentication.Foundations.CaGateReduction
public import TlsAuthentication.Foundations.CaFeedPublic
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.CaExactVisible
import all TlsAuthentication.Targets.Adversary

/-! # Wires for a request to an empty slot

The initial public input is the prefix of the CA tape. The consumed flag,
packet length and absence of a previous retry are literal bits. Packet
data can use any outputs computed by the calling round.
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

@[expose] public def requestPins (offset w id k : Nat) (pins : List Nat) :=
  publicPins offset w ++ literalPins offset (natBits id ++ [false] ++ natBits k) ++
    pins ++ literalPins offset [false]

public theorem request_pins (present :
    pins.map (wire (gates (initialBits p ++ rest) first)) = Exact.rawBits packet) :
    (requestPins first.length (initialBits p).length id packet.length pins).map
      (wire (gates (initialBits p ++ rest) first)) =
    initialBits p ++ natBits id ++ Cost.slotBits {pending := packet} := by
  simp only [requestPins,List.map_append,public_pins,literal_pins,present,Cost.slotBits,
    octets,vectorBits,Exact.rawBits,List.append_assoc]

public theorem request_bound (space : first.length + w + 1 ≤ 6*n)
    (hs : ∀ i ∈ pins, i ≤ 6*n) :
    ∀ i ∈ requestPins first.length w id k pins, i ≤ 6*n := by
  intro i mem
  simp only [requestPins,List.mem_append] at mem
  rcases mem with ((h|h)|h)|h
  · exact Nat.le_trans (public_pins_bounded _ _ _ h) space
  · have := literal_pins_bounded _ _ _ h
    omega
  · exact hs _ h
  have := literal_pins_bounded _ _ _ h
  omega

public theorem route_on_pins (present :
    pins.map (wire (gates (initialBits p ++ rest) first)) = Exact.rawBits packet) :
    (stack first choose (requestPins first.length (initialBits p).length id packet.length pins)).eval
      (initialBits p ++ rest) =
    choose.eval (initialBits p ++ natBits id ++ Cost.slotBits {pending := packet}) := by
  rw [stack_eval,request_pins present]

end TlsAuthentication.Foundations.Authority.Machine
