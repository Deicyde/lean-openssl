module

public import TlsAuthentication.Foundations.SignObsShape
import all TlsAuthentication.Foundations.SignOnlineContext
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignBitsFields

/-! # Compute just the wires inspected by the signing game

A single set of output addresses is used for all samples. Index wires
are constrained only on non-idle rows. Digest wires and the single
width flag are constrained only on rows where a message is inspected.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}


@[expose] public def restrict (P : A → Prop) (b : Bit A) : Bit A :=
  ⟨fun u => P u ∧ b.check u,b.value⟩

@[expose] public def columns (q : Resources) (m : A → Oracle.Move) (idx : A → Nat) :=
  digits 3 (fun u => (m u).tag) ++
    (digits (q.endpoint.log2+1) idx).map (restrict (fun u => (m u).tag ≠ 7)) ++
    (wide m :: digest m).map (restrict (fun u => UsesBody (m u)))

@[expose] public def count (n : Nat) := n.log2 + 389

public theorem columns_length : (columns q m idx).length = count q.endpoint := by
  have aux (js : List Nat) :
      (js.flatMap (fun j => (List.range 8).map
        (octet (fun u => (m u).left) (98+j)))).length = 8*js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
        ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  simp only [columns,List.length_append,List.length_map,List.length_cons,digest,aux,
    List.length_range,digits,List.length_ofFn,count]
  omega

private theorem fixed (b : Bool) :
    ∃ j, ∀ u : A, wire (gates (src u) code) j = b := by
  refine ⟨code.length+(if b then 1 else 0),?_⟩
  intro u
  refine Eq.trans (wire_after (false :: true :: src u) code (if b then 1 else 0)) ?_
  cases b <;> rfl

private theorem index_visible
    (h : BitsTest.Visible src (columns q m idx)) :
    Online.Available (fun u : {u // (m u).tag ≠ 7} => src u.val)
      (q.endpoint.log2+1) (fun u => idx u.val) := by
  intro j
  let b : Bit A := ⟨fun _ => True,fun u => (idx u).testBit j.val⟩
  have mem : b ∈ digits (q.endpoint.log2+1) idx := List.mem_ofFn.mpr ⟨j,rfl⟩
  obtain ⟨i,read⟩ := h _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem mem)))
  exact ⟨i,fun u => read u.val ⟨u.property,trivial⟩⟩

private theorem body_visible
    (h : BitsTest.Visible (fun u => gates (src u) code) (columns q m idx))
    (fmt : ∀ u, Online.Format (m u).left)
    (len : ∀ u, UsesBody (m u) → (m u).left.length = 130 ∨ (m u).left.length = 146) :
    Online.Packet (fun u : {u // UsesBody (m u)} => gates (src u.val) code)
      146 (fun u => (m u.val).left) := by
  have read (b : Bit A) (mem : b ∈ wide m :: digest m) :
      ∃ i, ∀ u, UsesBody (m u) → b.check u → wire (gates (src u) code) i = b.value u := by
    obtain ⟨i,val⟩ := h _ (List.mem_append_right _ (List.mem_map_of_mem mem))
    exact ⟨i,fun u ok hc => val u ⟨ok,hc⟩⟩
  constructor
  · intro j
    obtain ⟨w,hw⟩ := read (wide m) List.mem_cons_self
    obtain ⟨on,yes⟩ := fixed (src := src) (code := code) true
    obtain ⟨off,no⟩ := fixed (src := src) (code := code) false
    refine ⟨if j.val = 4 then w else if (130 : Nat).testBit j.val then on else off,?_⟩
    intro u
    rw [Online.length_bit (fmt u.val).length j]
    split
    · exact hw u.val u.property trivial
    split
    · rw [yes]
      have nz : (m u.val).left.length ≠ 0 := by have := len u.val u.property; omega
      simp [nz]
    exact no _
  intro j b
  by_cases start : j.val < 98
  · obtain ⟨i,e⟩ := fixed (src := src) (code := code)
      ((Online.marker[j.val]'(by rwa [Online.marker_length])).toNat.testBit b.val)
    exact ⟨i,fun u hu => by rw [e,Online.initial (fmt u.val) start hu]⟩
  have mem : octet (fun u => (m u).left) j.val b.val ∈ digest m := by
    exact List.mem_flatMap.mpr ⟨j.val-98,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b.val,List.mem_range.mpr b.isLt,by
        rw [Nat.add_sub_of_le (by omega : 98 ≤ j.val)]⟩⟩
  obtain ⟨i,e⟩ := read _ (List.mem_cons_of_mem _ mem)
  refine ⟨i,?_⟩
  intro u hu
  simpa only [octet,List.getElem?_eq_getElem hu,Option.getD_some] using e u.val u.property hu

@[expose] public def Resolves (pub : A → PublicInput) (q : Resources) (m : A → Oracle.Move)
    (idx : A → Nat) :=
  ∀ u, (m u).tag ≠ 7 → idx u ≤ q.endpoint ∧
    Source.keyAt (pub u) (idx u) = Source.keyAt (pub u) (m u).index

public theorem read {pub : A → PublicInput}
    (h : BitsTest.Visible (fun u => gates (src u) code) (columns q m idx))
    (chosen : Resolves pub q m idx)
    (small : ∀ u, (m u).tag < 8)
    (fmt : ∀ u, Online.Format (m u).left)
    (len : ∀ u, UsesBody (m u) → (m u).left.length = 130 ∨ (m u).left.length = 146) :
    ∃ r : Round, r.code = code ∧ fields r ≤ headCount q.endpoint ∧
      ∀ u, ∀ back, Source.Same (pub u) (Oracle.eval ⟨r,back⟩ (src u)) (m u) := by
  have main : Online.Available (fun u => gates (src u) code) 3 (fun u => (m u).tag) :=
    BitsTest.read_digits (fun _ hx => h _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  obtain ⟨tag,one⟩ := Online.word main small
  obtain ⟨arg,two⟩ := Online.word (index_visible h) (fun u =>
    Nat.lt_of_le_of_lt (chosen u.val u.property).1 Nat.lt_log2_self)
  obtain ⟨sizes,payload,lim,cap,three⟩ := Online.packet (body_visible h fmt len)
    (fun u => by have := len u.val u.property; omega) (by decide)
  refine ⟨⟨code,tag,arg.toList,sizes,payload⟩,rfl,?_,?_⟩
  · simp only [fields,headCount,cap,Vector.length_toList]
    omega
  intro u back
  refine ⟨one u,?_⟩
  by_cases idle : (m u).tag = 7
  · exact .inl idle
  right
  constructor
  · change Source.keyAt _ (readNat (gates (src u) code) arg.toList) = _
    exact (congrArg (Source.keyAt (pub u)) (two ⟨u,idle⟩)).trans (chosen u idle).2
  by_cases reveal : (m u).tag = 6
  · exact .inl reveal
  exact .inr (three ⟨u,idle,reveal⟩)

end TlsAuthentication.Foundations.Signatures.Order.Observed
