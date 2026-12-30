module

public import TlsAuthentication.Foundations.CaPacket
import all TlsAuthentication.Foundations.SessionUnion

/-!
# Network histories that depend on the enrollment

The CA game already contains every directory credential under a one-bit
option flag. A successful disclosure copies the encoded octets alone.
An absent credential returns the encoding of the empty list. Only the
wiring needs to be fixed across a family of inputs.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Exact Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

@[expose] public def span (start len : Nat) :=
  (List.range len).map fun i => start + i + 2

public theorem span_read (before field after : Bits) :
    tape (span before.length field.length) (before ++ field ++ after) = field := by
  rw [tape,span,List.map_map]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_range,Function.comp_apply]
  change wire (before ++ field ++ after) (before.length+i) = field[i]
  rw [wire,List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi']
  rfl

@[expose] public def literal (bits : Bits) := bits.map fun b => if b then 1 else 0

private theorem const_read (bits input : Bits) : tape (literal bits) input = bits := by
  rw [tape,literal,List.map_map]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map,Function.comp_apply]
  cases bits[i] <;> rfl

@[expose] public def entry (d : Deployment Ω S) (u : Ω) (g : Grant) : Bits :=
  match d.server.credential (d.initial u) g.key with
  | none => [false]
  | some secret => true :: octets secret

@[expose] public def header (d : Deployment Ω S) (en : Enrollment Ω) (u : Ω) :=
  initialBits (d.publicInput u) ++ (en.book u).publicBits ++
    natBits (d.publicInput u).directory.length

public inductive Reply where
  | fixed (bits : Bits)
  | disclosure (index : Nat)

@[expose] public def Reply.bits (d : Deployment Ω S) (u : Ω) : Reply → Bits
  | .fixed bits => bits
  | .disclosure i =>
    match (d.publicInput u).directory[i]? with
    | none => []
    | some g => octets ((d.server.credential (d.initial u) g.key).getD [])

@[expose] public def Reply.pins (d : Deployment Ω S) (en : Enrollment Ω) (u : Ω) : Reply → List Nat
  | .fixed bits => literal bits
  | .disclosure i =>
    match (d.publicInput u).directory[i]? with
    | none => []
    | some g =>
      match d.server.credential (d.initial u) g.key with
      | none => literal (octets [])
      | some secret =>
        let before := ((d.publicInput u).directory.take i).flatMap (entry d u)
        span ((header d en u).length + before.length + 1) (octets secret).length

public theorem Reply.read (d : Deployment Ω S) (en : Enrollment Ω) (u : Ω) (r : Reply) :
    tape (r.pins d en u) (authorityInput d.game en.book u) = r.bits d u := by
  cases r with
  | fixed bits => exact const_read _ _
  | disclosure i =>
    simp only [pins,bits]
    cases choose : (d.publicInput u).directory[i]? with
    | none => rfl
    | some g =>
      simp only
      cases key : d.server.credential (d.initial u) g.key with
      | none => exact const_read (octets []) _
      | some secret =>
        let xs := (d.publicInput u).directory
        let before := (xs.take i).flatMap (entry d u)
        let after := (xs.drop (i+1)).flatMap (entry d u)
        have all : authorityInput d.game en.book u =
            (header d en u ++ before ++ [true]) ++ octets secret ++ after := by
          change (initialBits (d.publicInput u) ++ (en.book u).publicBits) ++
            (natBits xs.length ++ xs.flatMap (entry d u)) = _
          have eq : xs.flatMap (entry d u) = before ++ (true :: octets secret) ++ after := by
            have decomp : xs = xs.take i ++ g :: xs.drop (i+1) := by
              conv => lhs; rw [← List.take_append_drop i xs]
              congr 1
              apply List.ext_getElem?
              intro j
              cases j with
              | zero => simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using choose
              | succ j =>
                rw [List.getElem?_cons_succ,List.getElem?_drop,List.getElem?_drop,
                  show i+(j+1)=i+1+j by omega]
            conv => lhs; rw [decomp,List.flatMap_append,List.flatMap_cons]
            simp only [before,after,entry,key,List.append_assoc]
          rw [eq]
          simp only [header,xs,List.append_assoc,List.cons_append,List.nil_append]
        rw [all]
        simpa only [before,xs,Nat.zero_add,Option.getD_some,List.length_append,List.length_cons,List.length_nil] using
          span_read (header d en u ++ before ++ [true]) (octets secret) after


@[expose] public def historyLayout (d : Deployment Ω S) (en : Enrollment Ω) (u : Ω)
    (rs : List Reply) : List Nat :=
  span 0 (initialBits (d.publicInput u)).length ++ rs.flatMap (Reply.pins d en u)

public theorem layout_read (d : Deployment Ω S) (en : Enrollment Ω) (u : Ω)
    (rs : List Reply) :
    tape (historyLayout d en u rs) (authorityInput d.game en.book u) =
      initialBits (d.publicInput u) ++ rs.flatMap (Reply.bits d u) := by
  have replies : tape (rs.flatMap (Reply.pins d en u)) (authorityInput d.game en.book u) =
      rs.flatMap (Reply.bits d u) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons,tape,List.map_append] at ih ⊢
      have h := r.read d en u
      rw [tape] at h
      rw [h,ih]
  rw [historyLayout,tape,List.map_append]
  rw [tape] at replies
  rw [replies]
  apply congrArg (fun xs => xs ++ rs.flatMap (Reply.bits d u))
  simp only [authorityInput,Deployment.game,List.append_assoc]
  exact span_read [] (initialBits (d.publicInput u)) ((en.book u).publicBits ++ _)

/-- The transcript of indices can also change with the sample, provided
the wires used by the reduction remain the same. -/
public theorem history_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (r : Round) (mem : r ∈ a.val)
    (pins : Advice d → List Nat) (base : Advice d → Nat) (rs : Ω → List Reply)
    (offset : Advice d → Offset) :
    d.law.probability (fun u =>
      let z := advice d plan u
      let pub := initialBits (d.publicInput u)
      let bits := gates (pub ++ (rs u).flatMap (Reply.bits d u)) r.code
      historyLayout d en u (rs u) = pins z ∧ (en.book u).Forgery
        (candidateAt (((Oracle.payload bits r).drop (base z)).take 16384)
          (readNat bits (offset z).toList))) ≤ e.authority := by
  refine Rat.le_trans ?_ (network_bound (e := e) env ca a r mem pins base
    (fun u => (rs u).flatMap (Reply.bits d u)) offset)
  apply Origins.event_le
  intro u _ h
  exact ⟨h.1 ▸ layout_read d en u (rs u),h.2⟩

public theorem escape {a : d.Attacker} {z : Advice d}
    (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (large : Cut.Large d plan en q e a z) (tests : Nat → Trial d.limits) :
    ∃ u body key, d.law.support u ∧ Cut.Source d plan q a z u body key ∧
      ∀ j, j < 16384 → ¬ Trial.Hit d en (tests j) u := by
  obtain ⟨u,body,key,hu,src,_,miss⟩ := large.escape env ca (fun j => (tests j).player q)
    (fun j _ => (tests j).eligible env.cost)
  exact ⟨u,body,key,hu,src,fun i hi ok => miss i hi (Trial.win env _ hu ok)⟩

end TlsAuthentication.Foundations.Authority.Packet
