module

public import TlsAuthentication.Foundations.CaExact

/-!
# Reusing an actual network round with a fixed past reply tape

The public input is copied bit for bit. Keeping its length explicit
prevents the CA book and credentials appended by the game from leaking
into out-of-bounds reads by the network program. No bound on the number
of different packet values or input dependencies is needed.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

@[expose] public def historyPins (width : Nat) (answers : Bits) : List Nat :=
  (List.range width).map (fun j => j+2) ++ answers.map (fun bit => if bit then 1 else 0)

public theorem history_allowed (width : Nat) (answers : Bits) :
    Admissible (historyPins width answers) := by
  intro j p eq
  unfold historyPins at eq
  by_cases small : j < width
  · rw [List.getElem?_append_left (by simpa only [List.length_map,List.length_range] using small),
      List.getElem?_map,List.getElem?_range small,Option.map_some] at eq
    cases eq
    omega
  · rw [List.getElem?_append_right (by rw [List.length_map,List.length_range]; omega)] at eq
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? eq)
    split <;> omega

public theorem history_read (pub suffix answers : Bits) :
    tape (historyPins pub.length answers) (pub ++ suffix) = pub ++ answers := by
  unfold tape historyPins
  rw [List.map_append,List.map_map,List.map_map]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.getElem_map,List.getElem_range,Function.comp_apply]
    change wire (pub ++ suffix) i = pub[i]
    rw [wire,List.getElem?_append_left hi',List.getElem?_eq_getElem hi']
    rfl
  · apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.getElem_map,Function.comp_apply]
    cases answers[i] <;> rfl

public theorem round_le {rs : Program} {r : Round} (member : r ∈ rs) : r.size ≤ Circuit.size rs := by
  induction rs with
  | nil => cases member
  | cons s ss ih =>
    change r.size ≤ s.size + Circuit.size ss
    rcases List.mem_cons.mp member with rfl | next
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih next) (Nat.le_add_left _ _)

/-- Use any actual round of this attacker. Empty replies instantiate
the first-round case. -/
@[expose] public def network (a : d.Attacker) (r : Round) (member : r ∈ a.val)
    (width : Nat) (answers : Bits) (offset : Nat) : Trial d.limits :=
  ⟨r,historyPins width answers,offset,Nat.le_trans (round_le member) a.property.2,
    history_allowed _ _⟩

public theorem network_candidate (a : d.Attacker) (r : Round) (member : r ∈ a.val)
    (width : Nat) (answers : Bits) (offset : Nat) (ω : Ω)
    (length : (initialBits (d.publicInput ω)).length = width) :
    (network a r member width answers offset).candidate (authorityInput d.game en.book ω) =
      candidateAt (Oracle.payload (gates (initialBits (d.publicInput ω) ++ answers) r.code) r)
        offset := by
  subst width
  simp only [Trial.candidate,network,authorityInput,Deployment.game,List.append_assoc]
  rw [history_read]

public theorem network_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (r : Round) (member : r ∈ a.val) (width offset : Advice d → Nat)
    (answers : Advice d → Bits) :
    d.law.probability (fun ω =>
      let z := advice d plan ω
      let pub := initialBits (d.publicInput ω)
      pub.length = width z ∧ (en.book ω).Forgery
        (candidateAt (Oracle.payload (gates (pub ++ answers z) r.code) r) (offset z))) ≤
          e.authority := by
  let s := fun z => network a r member (width z) (answers z) (offset z)
  have charged := hit_bound env ca s
  refine Rat.le_trans ?_ charged
  have part := d.law.probability_le_add
    (P := fun ω =>
      let z := advice d plan ω
      let pub := initialBits (d.publicInput ω)
      pub.length = width z ∧ (en.book ω).Forgery
        (candidateAt (Oracle.payload (gates (pub ++ answers z) r.code) r) (offset z)))
    (Q := Hit d plan en s) (Bad := fun _ => False) (by
      intro ω _ _ h
      unfold Hit s
      rw [network_candidate a r member _ _ _ ω h.1]
      exact h.2)
  rwa [d.law.probability_false,Rat.add_zero] at part

end TlsAuthentication.Foundations.Authority.Exact
