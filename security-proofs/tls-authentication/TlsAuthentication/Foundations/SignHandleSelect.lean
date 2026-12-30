module

public import TlsAuthentication.Foundations.SignHandleLookup

/-!
# A terminal selector for multiple rotating service keys

A public label selects a certificate, not a directory position. The
compiler computes the first matching row of the fixed profile and
charges just one table entry per possible label. No key material is
baked into the circuit. Both payloads may vary within a single label.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Online Authority

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {s : Round} {tail more : List Nat}

@[expose] public def firstSlot (profile : EnrollmentProfile) (c : Nat) : Nat :=
  (profile.grants.map (fun row => row.2.1)).idxOf c

public theorem firstSlot_ok (p : PublicInput) (ca : Authority) {g : Grant}
    (hg : g ∈ p.directory) :
    slot p (firstSlot (EnrollmentProfile.ofInput p ca) g.certificateIndex) =
      some g.certificateIndex := by
  let ord := p.directory.map Grant.certificateIndex
  have mem : g.certificateIndex ∈ ord := List.mem_map_of_mem hg
  have lt := List.idxOf_lt_length_iff.mpr mem
  have found : ord[ord.idxOf g.certificateIndex]? = some g.certificateIndex := by
    rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  simp only [firstSlot,EnrollmentProfile.ofInput,List.map_map,Function.comp_def,slot]
  unfold ord at found
  rw [List.getElem?_map] at found
  exact found

/-- The projected public bits need only identify a published certificate
for the accepted key. A different certificate or a different alias may
be used for each draw. The same prior table covers every supported draw. -/
public theorem terminal_labels (env : Conditional.Environment d plan en q)
    (head : List Nat) (labels : List Bits) (cert : Bits → Nat)
    (width : ∀ x ∈ labels, x.length = head.length)
    (afford : Lookup.budget head.length (q.endpoint.log2+1) labels.length + 23 ≤ d.limits.work)
    (observed : ∀ v : Supported d plan q a z,
      let label := Exact.tape head (live a.val.length v)
      let p := d.publicInput v.val
      label ∈ labels ∧ ∃ g ∈ p.directory, g.certificateIndex = cert label ∧
        keyAt p (needed a.val.length v).index = some g.key)
    (ps : s.size ≤ d.limits.work)
    (body : Body (lines blank tail (live a.val.length : Supported d plan q a z → Bits)))
    (signature : Packet (lines s more (live a.val.length : Supported d plan q a z → Bits))
      65535 (fun v => (needed a.val.length v).right)) :
    Terminal d plan q a z := by
  obtain ⟨profile,fixed⟩ := env.enrollment.profile
  let idx := fun bits => firstSlot profile (cert bits)
  let n := q.endpoint.log2+1
  let r := Selector.circuit head.length n labels idx
  have pr : r.size ≤ d.limits.work := Nat.le_trans (Selector.price _ _ _ _) afford
  refine terminal_body env pr ps (Selector.body r head tail body) signature _
    (Selector.available _ head tail n labels idx width (fun v => (observed v).1)) ?_
  intro v
  obtain ⟨g,mem,h,eq⟩ := (observed v).2
  unfold idx
  rw [← h,← fixed v.val v.property.1,
    slot_key env.registry v.property.1 (firstSlot_ok _ _ mem),eq]
  obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp mem
  have atGrant : slot (d.publicInput v.val) i = some g.certificateIndex := by
    rw [slot,row,Option.map_some]
  exact (slot_key env.registry v.property.1 atGrant).symm.trans (keyAt_eq.mpr ⟨g,row,rfl⟩)

end TlsAuthentication.Foundations.Signatures.Order.Source
