module

public import TlsAuthentication.Foundations.CaFeedPacket
public import TlsAuthentication.Foundations.CaFeedVisit
public import TlsAuthentication.Foundations.CaFeedPins
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.CaExactVisible
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Foundations.Randomness

/-! # Compiling the first request from the CA input

The same round is used for every enrollment with this public width,
destination slot and transmitted packet length. Neither packet contents
nor any public field is advice.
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

@[expose] public def packetCode (round : Round) (w : Nat) :=
  stack [] (roundCode round) (publicPins 0 w)

@[expose] public def firstPacket (round : Round) (p : PublicInput) :=
  Oracle.payload (gates (initialBits p) round.code) round

@[expose] public def packetPins (round : Round) (w id k : Nat) :=
  let r := packetCode round w
  requestPins r.gates.length w id k (r.out.take (8*k))

@[expose] public def routeCode (round : Round) (choose : Cost.Code) (w id k : Nat) :=
  stack (packetCode round w).gates choose (packetPins round w id k)

public theorem first_packet (width : (initialBits p).length = w)
    (size : (firstPacket round p).length = k) :
    ((packetCode round w).out.take (8*k)).map
      (wire (gates (initialBits p ++ rest) (packetCode round w).gates)) =
      Exact.rawBits (firstPacket round p) := by
  subst w k
  have out := stack_payload_length_pins round [] (publicPins 0 (initialBits p).length)
    (initialBits p ++ rest)
  dsimp only at out
  rw [show 0 = ([] : Code).length from rfl,public_pins] at out
  exact out

public theorem first_route (width : (initialBits p).length = w)
    (size : (firstPacket round p).length = k) :
    (routeCode round choose w id k).eval (initialBits p ++ rest) =
      choose.eval (initialBits p ++ natBits id ++ Cost.slotBits {pending := firstPacket round p}) := by
  subst w k
  exact route_on_pins (first_packet rfl rfl)

public theorem feed_input (width : (initialBits (d.publicInput u)).length = w)
    (size : (firstPacket round (d.publicInput u)).length = k) :
    (routeCode round choose w id k).eval (authorityInput d.game en.book u) =
      choose.eval (initialBits (d.publicInput u) ++ natBits id ++
        Cost.slotBits {pending := firstPacket round (d.publicInput u)}) := by
  rw [authorityInput,List.append_assoc]
  exact first_route width size

end TlsAuthentication.Foundations.Authority.Machine
