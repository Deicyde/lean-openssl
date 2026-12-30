module

public import TlsAuthentication.Foundations.CaFeedSize
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary

/-! # The first compiled directive on actual executions

One router works for every enrollment and network program. Fixing
the header lengths and the destination determines the wiring, leaving
the whole packet to be computed by the network circuit.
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

@[expose] public def FirstRequest (p : PublicInput) (round : Round) (w id k : Nat) :=
  let regs := gates (initialBits p) round.code
  (initialBits p).length = w ∧ readNat regs round.tag.toList = 5 ∧
    readNat regs round.argument = id ∧ (firstPacket round p).length = k

public theorem first_directive (env : Conditional.Environment d plan en q) :
    ∃ choose : Cost.Code, choose.size ≤ q.endpoint ∧
      ∀ (a : d.Attacker) round tail, a.val = round :: tail →
        ∀ w id k, w ≤ q.endpoint → id < plan.slots →
        let route := routeCode round choose w id k
        8 * fee route.gates ≤ 50*q.endpoint ∧
        ∀ u, d.law.support u → FirstRequest (d.publicInput u) round w id k →
          let p := d.publicInput u
          let raw := route.eval (authorityInput d.game en.book u)
          let choice := plan.choose p id {pending := firstPacket round p}
          raw = Cost.directive choice ∧ readDirective p raw = some choice := by
  obtain ⟨code,_,price,_,actual⟩ := ServiceRun.actual_routing env.server env.cost.size.routing
  refine ⟨code,price,?_⟩
  intro a round tail head w id k hw hi
  have low := env.cost.traffic
  have network := env.cost.size.network
  have size := (initial_capacity head []).1
  refine ⟨route_fee (by omega) hw (by omega) price,?_⟩
  intro u hu first
  obtain ⟨width,tag,destination,len⟩ := first
  subst id
  have visit := initial_visit plan (u := u) ⟨[],none,[]⟩ head tag
  have raw := (actual u hu a _ _ _ _ visit hi).1
  dsimp only
  rw [feed_input width len]
  have encoded : code.eval (initialBits (d.publicInput u) ++
      natBits (readNat (gates (initialBits (d.publicInput u)) round.code) round.argument) ++
      Cost.slotBits {pending := firstPacket round (d.publicInput u)}) =
      Cost.directive (plan.choose (d.publicInput u)
        (readNat (gates (initialBits (d.publicInput u)) round.code) round.argument)
        {pending := firstPacket round (d.publicInput u)}) := raw
  rw [encoded]
  exact ⟨rfl,read_directive (env.registry.handles u hu).1
    (fun _ => visited_enrolled env.server hu visit hi rfl)⟩

end TlsAuthentication.Foundations.Authority.Machine
