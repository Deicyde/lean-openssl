module

public import TlsAuthentication.Foundations.CaFeedTaps
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsFields

/-! # Adaptive per-bit readout after the first routing computation

For each output bit a decision uses one tap, then chooses a second tap
as a function of the first answer. It never observes how the input
was assigned to this part of the certificate position.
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

@[expose] public def Tap.readAt (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (round : Round) (id : Nat) (u : Ω) (t : Tap) :=
  let p := d.publicInput u
  t.value round (authorityInput d.game en.book u) p
    (plan.choose p id {pending := firstPacket round p})

@[expose] public def TwoReads (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (round : Round) (id : Nat) (sample : A → Ω) (f : Bit A) :=
  ∃ (x : Tap) (y : Bool → Tap) (F : Bool → Bool → Bool), ∀ u, f.check u →
    ∃ b c, x.readAt d plan en round id (sample u) = some b ∧
      (y b).readAt d plan en round id (sample u) = some c ∧ f.value u = F b c

public theorem two_reads {sample : A → Ω} {f : Bit A}
    (live : ∀ u, FirstRequest (d.publicInput (sample u)) round w id k)
    (correct : ∀ u, let p := d.publicInput (sample u)
      (routeCode round choose w id k).eval (authorityInput d.game en.book (sample u)) =
        Cost.directive (plan.choose p id {pending := firstPacket round p}))
    (read : TwoReads d plan en round id sample f) :
    Reads (fun u => gates (authorityInput d.game en.book (sample u))
      (routeCode round choose w id k).gates) f.value 2 f.check := by
  obtain ⟨x,y,F,pick⟩ := read
  let addr := Tap.address round choose w id k
  refine ⟨addr x,fun b => ⟨addr (y b),fun c => ?_⟩⟩
  have exactBit (u : A) (hu : f.check u)
      (hx : wire (gates (authorityInput d.game en.book (sample u))
          (routeCode round choose w id k).gates) (addr x) = b)
      (hy : wire (gates (authorityInput d.game en.book (sample u))
          (routeCode round choose w id k).gates) (addr (y b)) = c) : f.value u = F b c := by
    obtain ⟨s,t,first,second,result⟩ := pick u hu
    have one := tap_value (t := x) (live u).1 (correct u) first
    have sb : s = b := one.symm.trans hx
    rw [sb] at second result
    have two := tap_value (t := y b) (live u).1 (correct u) second
    rw [result,two.symm.trans hy]
  intro u v hu hv
  exact (exactBit u hu.1.1 hu.1.2 hu.2).trans (exactBit v hv.1.1 hv.1.2 hv.2).symm

end TlsAuthentication.Foundations.Authority.Machine
