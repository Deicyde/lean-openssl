module

public import TlsAuthentication.Foundations.SignHandleSelect
public import TlsAuthentication.Foundations.SignHandleScheme
import all TlsAuthentication.Foundations.SignOnlineContext

/-!
# Selecting by public bits of the accepted key

For up to 128 labels of 32 bits each and directory positions fitting
32 bits, the lookup fits the minimum network budget even when the
endpoint bound is much larger. The tag, width, transcript digest and
signature are independent of the table. The label need only identify
a certificate slot among active grants and may have collisions.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Online Authority

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {s : Round} {head tail more : List Nat}

public theorem selector_price (cost : Adequate d plan en q)
    {labels : List Bits} (count : labels.length ≤ 128) (idx : Bits → Nat) :
    (Selector.circuit 32 32 labels idx).size ≤ d.limits.work := by
  have fee : Lookup.budget 32 32 128 + 23 ≤ 2^24 := by decide +kernel
  exact Nat.le_trans (Selector.price 32 32 labels idx)
    (Nat.le_trans (Nat.add_le_add_right (Lookup.budget_mono count) 23)
      (Nat.le_trans fee cost.traffic))

/-- A key label need not reveal a full key. The dictionary is a property
of the enrolled active keys before sampling a transcript. On a supported
terminal tape only the accepted key's label must be readable. -/
public theorem terminal_key (env : Conditional.Environment d plan en q)
    (label : Key → Bits) (labels : List Bits) (cert : Bits → Nat)
    (count : labels.length ≤ 128) (width : ∀ x ∈ labels, x.length = 32)
    (registry : ∀ ω, d.law.support ω →
      let p := d.publicInput ω
      p.directory.length ≤ 2^32 ∧ ∀ g ∈ p.directory, activeAt p g →
        label g.key ∈ labels ∧ cert (label g.key) = g.certificateIndex)
    (size : head.length = 32)
    (observed : ∀ v : Supported d plan q a z, ∀ k,
      keyAt (d.publicInput v.val) (needed a.val.length v).index = some k →
      Exact.tape head (live a.val.length v) = label k)
    (ps : s.size ≤ d.limits.work)
    (body : Body (lines blank tail (live a.val.length : Supported d plan q a z → Bits)))
    (signature : Packet (lines s more (live a.val.length : Supported d plan q a z → Bits))
      65535 (fun v => (needed a.val.length v).right)) :
    Terminal d plan q a z := by
  obtain ⟨profile,fixed⟩ := env.enrollment.profile
  let idx := fun bits => firstSlot profile (cert bits)
  let val := fun v : Supported d plan q a z => idx (Exact.tape head (live a.val.length v))
  let r := Selector.circuit head.length 32 labels idx
  have price : r.size ≤ d.limits.work := by
    unfold r
    rw [size]
    exact selector_price env.cost count idx
  have covers (v : Supported d plan q a z) :
      Exact.tape head (live a.val.length v) ∈ labels ∧ val v < 2^32 ∧
      keyAt (d.publicInput v.val) (val v) =
        keyAt (d.publicInput v.val) (needed a.val.length v).index := by
    obtain ⟨_,⟨g,mem,name,rfl,start,stop⟩,eq⟩ := selected env v
    have hw := v.property.1
    obtain ⟨bound,grants⟩ := registry v.val hw
    obtain ⟨inside,num⟩ := grants g mem ⟨name,start,stop⟩
    have read := observed v g.key eq
    have row : slot (d.publicInput v.val) (val v) = some g.certificateIndex := by
      unfold val idx
      rw [read,num,←fixed v.val hw]
      exact firstSlot_ok _ _ mem
    obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp row
    refine ⟨read.symm ▸ inside,Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose
      bound,?_⟩
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp mem
    have same : slot (d.publicInput v.val) i = some g.certificateIndex := by
      rw [slot,atRow,Option.map_some]
    rw [slot_key env.registry hw row,←slot_key env.registry hw same,eq]
    exact keyAt_eq.mpr ⟨g,atRow,rfl⟩
  refine terminal_body env price ps (Selector.body r head tail body) signature val ?_
    (fun v => (covers v).2.2)
  intro j
  by_cases lo : j.val < 32
  · exact Selector.available _ head tail 32 labels idx
      (fun x hx => (width x hx).trans size.symm) (fun v => (covers v).1) ⟨j.val,lo⟩
  obtain ⟨i,zero⟩ := constant r (head ++ tail) (live a.val.length : Supported d plan q a z → Bits) false
  refine ⟨i,fun v => (zero v).trans ?_⟩
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (covers v).2.1
    (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_lt lo)))).symm

end TlsAuthentication.Foundations.Signatures.Order.Source
