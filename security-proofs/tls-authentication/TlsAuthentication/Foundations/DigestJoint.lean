module

public import TlsAuthentication.Foundations.SessionCutPriceCases
public import TlsAuthentication.Foundations.DrawBalance
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.TranscriptObserved

/-!
# One transcript player for both kinds of signed evidence

A supported omission and a supported prefix discrepancy both yield the
exact fields of the same hash experiment. Fix any cell before seeing the
nonce. One representative per nonce suffices, including on retry.
-/

namespace TlsAuthentication.Foundations.Origins.DigestJoint
open Targets Composition Circuit Experiment Generator TranscriptReplay Spec.TlsConn
open Dictionary (nonce Hit Occurs)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {u : Ω} {P : Ω → Prop}

@[expose] public def Event (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (u : Ω) :=
  Hit d q a SignedOmission u ∨ SessionCut.Piece d plan q a .prefixHash u

public theorem occurrence (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (hit : Event d plan q a u) :
    Occurs d a u (nonce d a u) ∧ (nonce d a u).length = 32 := by
  rcases hit with om | pref
  · exact Dictionary.represented env hu om
  · exact Dictionary.represented env hu (T := Divergence) pref.1

@[expose] public def Entries (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (bs : Bytes) (f : Fields) : Prop :=
  ObservedFields d q a bs f ∨
    ∃ u, d.law.support u ∧ SessionCut.Piece d plan q a .prefixHash u ∧
    ∃ v last t b w left right,
      Composition.execute (spec d.address) (d.game.sample a u).input = .done v ∧
      Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) v last t b w ∧
      firstRandom b = bs ∧ DigestHit b left right ∧ f = ⟨Wire.bytes b.clientHello,left,right⟩

public theorem entries (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (hit : Event d plan q a u) : ∃ f, Entries d plan q a (nonce d a u) f := by
  rcases hit with om | pref
  · obtain ⟨f,h⟩ := TranscriptReplay.seen env hu om
    exact ⟨f,.inl h⟩
  have copy := pref
  obtain ⟨_,v,run,_,_,last,t,b,w,cap,_,_,op,peer,c,_,_,_,casesHit⟩ := copy
  have eq := Dictionary.chosen env hu (a := a) (bs := firstRandom b)
    ⟨v,last,t,b,w,run,cap,rfl⟩
  have produce (left right : Bytes) (dig : DigestHit b left right) :
      ∃ f, Entries d plan q a (nonce d a u) f :=
    ⟨_,.inr ⟨u,hu,pref,v,last,t,b,w,left,right,run,cap,eq.symm,dig,rfl⟩⟩
  change SessionCut.PrefixHit b w peer c at casesHit
  rcases casesHit with cert | ⟨_,_,retry⟩
  · exact produce _ _ cert
  · exact produce _ _ retry

public theorem valid_entry (env : Conditional.Environment d plan en q) {bs : Bytes} {f : Fields}
    (h : Entries d plan q a bs f) : Represents bs f := by
  rcases h with old | ⟨u,_,_,v,last,t,b,w,left,right,_,_,rfl,dig,rfl⟩
  · exact TranscriptReplay.valid env old
  · exact fun p first l r => dig.win p ⟨first,l,r⟩

@[expose] public noncomputable def costAt (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) :=
  work d.law P (nonce d a) (select (Entries d plan q a))

/-- The price depends on the chosen cell. It need not cover other
public inputs or other fixed values of the independent service coins. -/
public theorem compile_cell (env : Conditional.Environment d plan en q)
    (sub : ∀ u, d.law.support u → P u → Event d plan q a u) :
    ∃ p, Oracle.Eligible ⟨costAt d plan q a P,1,0⟩ p ∧
      ∀ u, d.law.support u → P u → TranscriptHash.Win (nonce d a u) p := by
  exact TranscriptReplay.compile
    (fun u hu hp => (occurrence env hu (sub u hu hp)).2)
    (fun u hu hp => valid_entry env (select_spec (entries env hu (sub u hu hp))))

end TlsAuthentication.Foundations.Origins.DigestJoint
