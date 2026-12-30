module

public import TlsAuthentication.Foundations.GenExecSlice
public import TlsAuthentication.Foundations.GenExecSession
public import TlsAuthentication.Foundations.DigestRecognition
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.TranscriptObserved
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game

/-! # Two transcript players on exact sets of initial replies

Only supported, nonempty parts must be paid for. The partition may
depend on the independent sample and the whole ideal suffix. Its input
does not include the nonce challenge.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}

public abbrev Partition (Ω : Type) := Ω × Bytes → Ω → Bool

@[expose] public def sectionOf (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (f : Partition Ω) (i : Bool)
    (z : Ω × Bytes) (u : Ω) :=
  Slice d plan en q a P z u ∧ f z u = i

@[expose] public def Fits (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (fields : Bytes → Fields → Prop) :=
  ∃ f : Partition Ω, ∀ z, d.law.support z.1 → z.2.length = q.draws - 32 →
    ∀ u, d.law.support u → Slice d plan en q a P z u →
    work d.law (sectionOf d plan en q a P f (f z u) z)
      (nonce d a) (select fields) ≤ q.work

@[expose] public def witnessed (d : Deployment Ω S) (q : Resources) (a : d.Attacker)
    (bs : Bytes) (f : Fields) : Prop :=
  ∃ u, d.law.support u ∧ ServiceMass.Required d q a u ∧
    ∃ view last t b w left right,
      Composition.execute (spec d.address) (d.game.sample a u).input = .done view ∧
      Captured (Recorder.instrument Recorder.actual) d.address
        (d.game.sample a u) view last t b w ∧
      Origins.firstRandom b = bs ∧ Origins.DigestHit b left right ∧
      f = ⟨Wire.bytes b.clientHello,left,right⟩

public theorem witnessed_valid {f : Fields} (h : witnessed d q a bs f) : Represents bs f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,digest,rfl⟩ := h
  exact fun p first left right => digest.win p ⟨first,left,right⟩

public theorem witnessed_full (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hit : Digest d q a u) : ∃ f, witnessed d q a (nonce d a u) f := by
  obtain ⟨req,view,last,t,b,w,l,r,done,cap,digest⟩ := hit
  have same := Dictionary.chosen env hu (a := a) (bs := Origins.firstRandom b)
    ⟨view,last,t,b,w,done,cap,rfl⟩
  exact ⟨_,u,hu,req,view,last,t,b,w,l,r,done,cap,same.symm,digest,rfl⟩

end TlsAuthentication.Foundations.Generator.Machine
