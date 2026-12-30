module

public import TlsAuthentication.Foundations.SignSource
public import TlsAuthentication.Foundations.SignatureInput
import all TlsAuthentication.Foundations.SignatureInput
import all TlsAuthentication.Foundations.ReplayInputPublic

/-!
# Directory rows selected before enrollment

Only the certificate number of a row is needed. Even if a different
row is authorized, a row referring to the same published certificate
supplies the same key to the signature game.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {u v : Ω} {p : PublicInput} {k : Key} {i c : Nat}

@[expose] public def slot (p : PublicInput) (i : Nat) :=
  p.directory[i]?.map Grant.certificateIndex

public theorem slot_fixed (rand : RandomizedEnrollment d en)
    (hu : d.law.support u) (hv : d.law.support v) (i : Nat) :
    slot (d.publicInput u) i = slot (d.publicInput v) i := by
  obtain ⟨_,eq⟩ := rand.profile
  have h := congrArg (fun e : EnrollmentProfile => e.grants[i]?.map (fun row => row.2.1))
    ((eq u hu).trans (eq v hv).symm)
  simpa only [slot,EnrollmentProfile.ofInput,List.getElem?_map,Option.map_map,Function.comp_def]
    using h

@[expose] public def publishedKey (p : PublicInput) (c : Nat) : Option Key := do
  let raw ← p.publicCertificates[c]?
  let cert ← Spec.X509.decode raw
  Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo

public theorem slot_key (reg : Registered d en) (hw : d.law.support u)
    (row : slot (d.publicInput u) i = some c) :
    keyAt (d.publicInput u) i = publishedKey (d.publicInput u) c := by
  obtain ⟨g,atRow,rfl⟩ := Option.map_eq_some_iff.mp row
  rw [keyAt,atRow,Option.map_some]
  exact (at_index (reg.handles u hw).1 g (List.mem_of_getElem? atRow)).symm

public theorem selected (env : Conditional.Environment d plan en q)
    (u : Online.Supported d plan q a z) :
    ∃ k, (d.publicInput u.val).Allows (d.publicInput u.val).cfg.host k ∧
      keyAt (d.publicInput u.val) (Online.needed a.val.length u).index = some k := by
  obtain ⟨u,hw,hit⟩ := u
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have trace : Recorded d plan a z u x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  refine ⟨w.key,allow,?_⟩
  rw [Online.needed,Online.live,Synthesis.tape_eq _ cell run]
  exact keyAt_eq.mpr (policy_final env trace allow).1

@[expose] public def activeAt (p : PublicInput) (g : Grant) : Prop :=
  g.name = p.cfg.host ∧ g.start ≤ p.epoch ∧ p.epoch < g.stop

/-- A condition on one directory's metadata suffices for the whole law.
Inactive rows and rows for other names are unrestricted. -/
public theorem one_slot (env : Conditional.Environment d plan en q)
    (hu : d.law.support u)
    (unique : ∀ g ∈ (d.publicInput u).directory, activeAt (d.publicInput u) g →
      g.certificateIndex = c) :
    ∃ i, i ≤ q.endpoint ∧ ∀ v, d.law.support v → ∀ k,
      (d.publicInput v).Allows (d.publicInput v).cfg.host k →
      keyAt (d.publicInput v) i = some k := by
  obtain ⟨_,g,hg,name,_,start,stop⟩ := env.enrollment.target u hu
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hg
  have row : slot (d.publicInput u) i = some c := by
    rw [slot,hi,Option.map_some,unique g hg ⟨name,start,stop⟩]
  refine ⟨i,Nat.le_trans (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi).choose)
    (directory_length env.cost hu),?_⟩
  rintro v hv k ⟨f,mem,nm,rfl,lo,up⟩
  obtain ⟨_,fixed⟩ := env.enrollment.profile
  have eq := (fixed v hv).trans (fixed u hu).symm
  have names : (d.publicInput v).cfg.host = (d.publicInput u).cfg.host :=
    congrArg EnrollmentProfile.host eq
  have time : (d.publicInput v).epoch = (d.publicInput u).epoch :=
    congrArg EnrollmentProfile.epoch eq
  have grants := congrArg EnrollmentProfile.grants eq
  simp only [EnrollmentProfile.ofInput] at grants
  have member := List.mem_map_of_mem
    (f := fun h : Grant => (h.name,h.certificateIndex,h.start,h.stop)) mem
  rw [grants] at member
  obtain ⟨h,hh,id⟩ := List.mem_map.mp member
  simp only [Prod.mk.injEq] at id
  have act : activeAt (d.publicInput u) h := by
    unfold activeAt
    rw [id.1,id.2.2.1,id.2.2.2,←names,←time]
    exact ⟨nm,lo,up⟩
  have num : c = f.certificateIndex := (unique h hh act).symm.trans id.2.1
  rw [slot_key env.registry hv ((slot_fixed env.enrollment hv hu i).trans row),num]
  exact at_index (env.registry.handles v hv).1 f mem

end TlsAuthentication.Foundations.Signatures.Order.Source
