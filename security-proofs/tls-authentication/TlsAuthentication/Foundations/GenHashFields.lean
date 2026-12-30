module

public import TlsAuthentication.Foundations.GenHashCharge
public import TlsAuthentication.Foundations.GenHashCompile
public import TlsAuthentication.Foundations.GenHashLinked
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.TranscriptObserved

/-! # Computing both transcript responses from the nonce

Each location in a fixed section is an execution used to check the
circuit. The only oracle input is the 32-byte first random. The price
for one section may use the earlier table construction or three
separately compiled fields. These choices may vary across sections.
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
open Origins (sessionCost)
open Origins.ShareCases (Mismatch)
open Origins.SessionProduct (law Draw project)
open ServiceMass (Required)
open Spec.Tlsext Spec.Tls13
open Origins.ShareExact (Success)
variable {k i j off : Nat} {x : Draw Ω} {group : NamedGroup} {s : Suite} {f δ : Rat}
open Origins.ShareExact (channel success_gap digest_room accepts advice extracted)
open Origins.SessionProduct (scheduleWidth schedule_width Compiler EligiblePlayer outside slice)
attribute [local irreducible] Channel.exchange
variable {groups : List NamedGroup} {r : Recorder}
open Origins (SignedOmission)
open Dictionary (Hit)

open Origins.TranscriptReplay (ObservedFields select_spec)

public abbrev SectionRow (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (f : Partition Ω) (i : Bool)
    (z : Ω × Bytes) := {u : Ω // d.law.support u ∧ sectionOf d plan en q a P f i z u}

@[expose] public def ComputableFields (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (P : Ω → Prop)
    (seen : Bytes → Fields → Prop) :=
  ∃ f : Partition Ω, ∀ z, d.law.support z.1 → z.2.length = q.draws - 32 →
    ∀ i, (∃ u, d.law.support u ∧ sectionOf d plan en q a P f i z u) →
      let rows := SectionRow d plan en q a P f i z
      let key := fun t : rows => nonce d a t.val
      work d.law (sectionOf d plan en q a P f i z) (nonce d a) (select seen) ≤ q.work ∨
        ∃ fields : rows → Fields, (∀ t, seen (key t) (fields t)) ∧ HashCode q key fields

public theorem tables_suffice {seen : Bytes → Fields → Prop}
    (h : Fits d plan en q a P seen) : ComputableFields d plan en q a P seen := by
  obtain ⟨f,cost⟩ := h
  refine ⟨f,?_⟩
  rintro z hz len i ⟨u,hu,slice,rfl⟩
  exact .inl (cost z hz len u hu slice)

public theorem parts_of_computation {seen : Bytes → Fields → Prop}
    (valid : ∀ bs out, seen bs out → Represents bs out)
    (full : ∀ u, d.law.support u → P u → ∃ out, seen (nonce d a u) out)
    (size : ∀ u, d.law.support u → P u → (nonce d a u).length = 32)
    (computed : ComputableFields d plan en q a P seen) : HashParts d plan en q a P := by
  obtain ⟨f,ready⟩ := computed
  refine ⟨f,?_⟩
  intro z hz len i active
  have lengthOK (u : Ω) (hu : d.law.support u) (h : sectionOf d plan en q a P f i z u) :=
    size u hu h.1.1
  rcases ready z hz len i active with fit | ⟨fields,found,test⟩
  · obtain ⟨p,ok,plays⟩ := Origins.TranscriptReplay.compile (law := d.law)
      (N := nonce d a) (F := select seen) lengthOK
      (fun u hu h => valid _ _ (select_spec (full u hu h.1.1)))
    exact ⟨p,⟨ok.1,Nat.le_trans ok.2 fit⟩,plays⟩
  obtain ⟨p,ok,win⟩ := compile_hash (fun t => lengthOK _ t.property.1 t.property.2)
    (fun t => valid _ _ (found t)) test
  exact ⟨p,ok,fun u hu h => win ⟨u,hu,h⟩⟩

public theorem omission_computation (env : Conditional.Environment d plan en q)
    (computed : ComputableFields d plan en q a (Hit d q a SignedOmission) (ObservedFields d q a)) :
    HashParts d plan en q a (Hit d q a SignedOmission) :=
  parts_of_computation (fun _ _ => Origins.TranscriptReplay.valid env)
    (fun _ => Origins.TranscriptReplay.seen env)
    (fun _ hu h => (Dictionary.represented env hu h).2) computed

public theorem session_computation (env : Conditional.Environment d plan en q)
    (computed : ComputableFields d plan en q a (Digest d q a) (witnessed d q a)) :
    HashParts d plan en q a (Digest d q a) :=
  parts_of_computation (fun _ _ => witnessed_valid) (fun _ => witnessed_full env)
    (fun _ hu h => (Dictionary.represented env hu h.1).2) computed

end TlsAuthentication.Foundations.Generator.Machine
