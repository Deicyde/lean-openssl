module

public import TlsAuthentication.Foundations.GenExecDigest
public import TlsAuthentication.Foundations.GenExecKeys
import all TlsAuthentication.Foundations.OfferTable
import all TlsAuthentication.Foundations.ReplayTable

/-! # Building the decision by projecting different wires for each key

Every supported positive input contributes a conjunction of literals.
One clause can cover many inputs, including inputs of different sizes.
The compiler removes duplicates before charging its work. Projection is
always sound with the full range of wires.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Signatures.Order.BitsTest

variable {Ξ : Type} {law : Law Ξ} {project : Ξ → Ω} {coins : Ξ → Bytes}
  {P : Ω → Prop} {ε : Rat} {depth base : Nat}

@[expose] public def patterns (ks : List Bits) (pins : Bits → List Nat) : Pins.DNF :=
  (ks.map fun b => (pins b).map fun i => (i,wire b i)).eraseDups

public theorem pattern_match {ks : List Bits} {pins : Bits → List Nat} {bits : Bits} :
    Pins.accepts (patterns ks pins) bits ↔
      ∃ b ∈ ks, ∀ i ∈ pins b, wire b i = wire bits i := by
  simp only [Pins.accepts,patterns,List.mem_eraseDups,List.mem_map,Pins.matchesAll]
  constructor
  · rintro ⟨c,⟨b,mem,rfl⟩,ok⟩
    exact ⟨b,mem,fun i hi => (ok _ (List.mem_map.mpr ⟨i,hi,rfl⟩)).symm⟩
  rintro ⟨b,mem,same⟩
  refine ⟨_,⟨b,mem,rfl⟩,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact (same i hi).symm

@[expose] public def Separates (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (pins : Bits → List Nat) : Prop :=
  ∀ left, OfferedBits d plan en q a P left →
    ∀ v bs right, d.law.support v → bs.length = q.draws → Provided d plan en q v bs right →
      (∀ i ∈ pins left, wire left i = wire right i) → Linked d plan en q a P v bs

public theorem dense (env : Conditional.Environment d plan en q) :
    Separates d plan en q a P (fun _ => List.range (10*q.endpoint + 140000)) := by
  intro left pos v bs right hv _ prov same
  refine ⟨left,right,pos,prov,Authority.ReplayTable.extend_wires
    (width := 10*q.endpoint + 140000) ?_ ?_ (fun i hi => same i (List.mem_range.mpr hi))⟩
  · obtain ⟨u,xs,hu,_,⟨_,_,_,_,_,_,_,cap,pref,demand⟩,rfl⟩ := pos
    exact sent_limit env hu cap pref demand
  obtain ⟨_,_,rfl⟩ := prov
  exact Offer.ideal_limit env hv _ _

public theorem projected {pins : Bits → List Nat} (live : 0 < depth)
    (sep : Separates d plan en q a P pins)
    (fit : 4 * Pins.cost (patterns (keys d plan en q a P) pins) ≤ base) :
    ¬ Hard d plan en q a P depth base := by
  intro hard
  apply difficult_iff.mp hard
  apply Pins.testable_of_le _ live fit
  intro r
  rw [pattern_match]
  rcases r.property with ⟨pos,bit⟩ | ⟨v,bs,hv,len,prov,notLinked,bit⟩
  · exact ⟨fun _ => bit,fun _ => ⟨_,mem_keys.mpr pos,fun _ _ => rfl⟩⟩
  rw [bit]
  constructor
  · rintro ⟨b,mem,same⟩
    exact (notLinked (sep b (mem_keys.mp mem) v bs _ hv len prov same)).elim
  intro h
  contradiction

end TlsAuthentication.Foundations.Generator.Machine
