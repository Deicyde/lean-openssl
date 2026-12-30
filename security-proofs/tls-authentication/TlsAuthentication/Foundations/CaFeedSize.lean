module

public import TlsAuthentication.Foundations.CaFeedRound
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.CaGateStack
import all TlsAuthentication.Foundations.CaGateCalls
import all TlsAuthentication.Foundations.CaGateCode
import all TlsAuthentication.Foundations.CaPacketDisplacement
import all TlsAuthentication.Foundations.CaFeedPacket
import all TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Game

/-! # The first routing decision consumes two circuit calls

All packet wires, including those originally past the register file,
have addresses in range after relocation. Intermediate output lists are
used to select wires and incur their cost when referenced.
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

public theorem CA_width (cost : Adequate d plan en q) (hu : d.law.support u) :
    (initialBits (d.publicInput u)).length ≤ q.endpoint := by
  have room := cost.size.material u hu
  simp only [authorityInput,Deployment.game,List.length_append] at room
  omega

public theorem feed_pins_bound (low : 2^24 ≤ n) (width : w ≤ n) (size : round.size ≤ n) :
    ∀ j ∈ packetPins round w id k, j ≤ 6*n := by
  have paid := Nat.le_trans (gate_fee_le _) (Nat.le_trans (roundCode_size round) size)
  have count := gate_count_fee (roundCode round).gates
  apply request_bound
  · rw [packetCode,stack_length,List.length_nil]
    omega
  have shift : ∀ i ∈ (publicPins 0 w).map (·+2), i ≤ 2*n+2 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := public_pins_bounded 0 w j hj
    omega
  intro j hj
  have mem := List.mem_of_mem_take hj
  change j ∈ (roundCode round).out.map
    (Exact.atGate ((publicPins 0 w).map (· + 2)) (roundCode round).gates.length) at mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have := Packet.relocated_address shift
    (show (roundCode round).gates.length ≤ 2*n by omega) i
  omega

@[expose] public def feedCalls (round : Round) (choose : Cost.Code) (w id k : Nat) :
    List Fragment :=
  [.call (roundCode round) (publicPins 0 w),.call choose (packetPins round w id k)]

public theorem feed_calls :
    assembleCalls (feedCalls round choose w id k) = (routeCode round choose w id k).gates := rfl

public theorem feed_valid (low : 2^24 ≤ n) (width : w ≤ n) (size : round.size ≤ n)
    (small : choose.size ≤ n) :
    ∀ f ∈ feedCalls round choose w id k, Fragment.valid n f := by
  intro f hf
  simp only [feedCalls,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · refine ⟨Nat.le_trans (roundCode_size _) size,?_⟩
    intro j hj
    have := public_pins_bounded 0 w _ hj
    omega
  exact ⟨small,feed_pins_bound low width size⟩

public theorem route_fee (low : 2^24 ≤ n) (width : w ≤ n) (size : round.size ≤ n)
    (small : choose.size ≤ n) :
    8 * fee (routeCode round choose w id k).gates ≤ 50*n := by
  have bounded : ∀ j ∈ publicPins 0 w, j ≤ 6*n := by
    intro j hj
    have := public_pins_bounded 0 w _ hj
    omega
  have cost := Nat.le_trans (roundCode_size _) size
  have p := stack_fee (earlier := []) low cost (by simp) bounded
  rw [show fee [] = 0 from rfl] at p
  have c := Nat.le_trans (gate_fee_le _) cost
  have len := gate_count_fee (roundCode round).gates
  have s : (packetCode round w).gates.length ≤ 6*n := by
    rw [packetCode,stack_length,List.length_nil]
    omega
  have pay := stack_fee low small s (feed_pins_bound (k := k) (id := id) low width size)
  have := Nat.le_trans (gate_fee_le _) small
  unfold routeCode packetCode at *
  omega

end TlsAuthentication.Foundations.Authority.Machine
