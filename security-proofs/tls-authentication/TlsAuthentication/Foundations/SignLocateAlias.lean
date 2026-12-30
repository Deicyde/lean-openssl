module

public import TlsAuthentication.Foundations.SignLocateAnswer
public import TlsAuthentication.Foundations.SignHandleSelect
import all TlsAuthentication.Foundations.SignStageSplit

/-!
# Resolving terminal aliases from certificate indices

A fixed enrollment profile fixes the directory positions associated with
a certificate number. The actual certificates and keys can vary across
the supported draws, including draws with identical probe outcomes.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest
open Observed (Resolves publicAt)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {src : A → Bits}

private theorem by_pins (pins : List Nat) (small : pins.length ≤ 29)
    {f : A → Nat} (same : ∀ u v, pins.map (wire (src u)) = pins.map (wire (src v)) → f u = f v)
    (digest : Simple src (hashFields row) 29) :
    Simple src (remainingFields row f) 29 := by
  intro col mem
  rcases List.mem_append.mp mem with head | rest
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp head
    apply Observed.reads_weaken (depth := 0 + pins.length) _ (by omega)
    apply Observed.merge_reads (depth := 0) pins
    intro bs u v hu hv
    exact congrArg (fun n : Nat => n.testBit i.val) (same u v (hu.2.trans hv.2.symm))
  exact digest col rest

/-- One active certificate index at a single supported draw permits
using one fixed directory position on the entire family. -/
public theorem single_alias (env : Conditional.Environment d plan en q) {ω : Ω} {c : Nat}
    (hw : d.law.support ω)
    (unique : ∀ g ∈ (d.publicInput ω).directory, Source.activeAt (d.publicInput ω) g →
      g.certificateIndex = c)
    (digest : Simple src (hashFields row) 29) :
    ∃ f : A → Nat, Resolves (publicAt row) q (needed a.val.length ∘ row) f ∧
      Simple src (remainingFields row f) 29 := by
  obtain ⟨i,le,ok⟩ := Source.one_slot env hw unique
  refine ⟨fun _ => i,?_,by_pins [] (by decide) (fun _ _ _ => rfl) digest⟩
  intro u _
  obtain ⟨k,allow,key⟩ := Source.selected env (row u)
  exact ⟨le,(ok _ (row u).property.1 k allow).trans key.symm⟩

/-- The probes may distinguish any valid certificate alias. No key
value is required to be constant on a probe cell. -/
public theorem alias_by_cert (env : Conditional.Environment d plan en q)
    (pins : List Nat) (small : pins.length ≤ 29) (cert : A → Nat)
    (same : ∀ u v, pins.map (wire (src u)) = pins.map (wire (src v)) → cert u = cert v)
    (valid : ∀ u, ∃ g ∈ (publicAt row u).directory, g.certificateIndex = cert u ∧
      Source.keyAt (publicAt row u) (needed a.val.length (row u)).index = some g.key)
    (digest : Simple src (hashFields row) 29) :
    ∃ f : A → Nat, Resolves (publicAt row) q (needed a.val.length ∘ row) f ∧
      Simple src (remainingFields row f) 29 := by
  obtain ⟨profile,fixed⟩ := env.enrollment.profile
  refine ⟨fun u => Source.firstSlot profile (cert u),?_,by_pins pins small
    (fun u v eq => congrArg (Source.firstSlot profile) (same u v eq)) digest⟩
  intro u _
  obtain ⟨g,mem,num,key⟩ := valid u
  have hw := (row u).property.1
  have hit : Source.slot (publicAt row u) (Source.firstSlot profile (cert u)) =
      some g.certificateIndex := by
    rw [← num,← fixed _ hw]
    exact Source.firstSlot_ok _ _ mem
  obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨Nat.le_trans (Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).choose)
    (directory_length env.cost hw),?_⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have rowj : Source.slot (publicAt row u) j = some g.certificateIndex := by
    rw [Source.slot,hj,Option.map_some]
  exact (Source.slot_key env.registry hw hit).trans
    ((Source.slot_key env.registry hw rowj).symm.trans
      ((Source.keyAt_eq.mpr ⟨g,hj,rfl⟩).trans key.symm))

/-- It suffices to identify the selected certificate number even if
several policy rows have that same number. -/
public theorem few_aliases (env : Conditional.Environment d plan en q)
    (pins : List Nat) (small : pins.length ≤ 29)
    (same : ∀ u v, pins.map (wire (src u)) = pins.map (wire (src v)) →
      Source.slot (publicAt row u) (needed a.val.length (row u)).index =
      Source.slot (publicAt row v) (needed a.val.length (row v)).index)
    (digest : Simple src (hashFields row) 29) :
    ∃ f : A → Nat, Resolves (publicAt row) q (needed a.val.length ∘ row) f ∧
      Simple src (remainingFields row f) 29 := by
  let cert (u : A) :=
    (Source.slot (publicAt row u) (needed a.val.length (row u)).index).getD 0
  refine alias_by_cert env pins small cert
    (fun u v eq => congrArg (fun n => n.getD 0) (same u v eq)) ?_ digest
  intro u
  obtain ⟨_,_,key⟩ := Source.selected env (row u)
  obtain ⟨g,hg,rfl⟩ := Source.keyAt_eq.mp key
  refine ⟨g,List.mem_of_getElem? hg,?_,key⟩
  simp only [cert,Source.slot,publicAt,hg,Option.map_some,Option.getD_some]

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
