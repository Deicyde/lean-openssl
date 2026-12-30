module

public import TlsAuthentication.Foundations.SignOnlineBill
import all TlsAuthentication.Foundations.LookupBytes
import all TlsAuthentication.Foundations.SignWireRead

/-!
# Synthesizing variable-length moves one output bit at a time

A column is one Boolean function of the supported runs. It can come
from any live reply, the public input, or a register after the projected
round executes. Positions beyond the transmitted length are don't-cares.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Circuit Authority Authority.Exact Registers Spec.TlsConn

variable {A : Type} {q : Resources} {l : Limits} {r : Round}
  {input : A → Bits} {pins : List Nat} {m : A → Oracle.Move}

@[expose] public def lines (r : Round) (pins : List Nat) (input : A → Bits) (u : A) :=
  gates (Exact.tape pins (input u)) r.code

@[expose] public def Available (source : A → Bits) (width : Nat) (val : A → Nat) : Prop :=
  ∀ j : Fin width, ∃ i, ∀ u, wire (source u) i = (val u).testBit j.val

@[expose] public def Packet (source : A → Bits) (capacity : Nat) (xs : A → Bytes) : Prop :=
  Available source 16 (fun u => (xs u).length) ∧
  ∀ j : Fin capacity, ∀ b : Fin 8, ∃ i, ∀ u, ∀ h : j.val < (xs u).length,
    wire (source u) i = ((xs u)[j.val]'h).toNat.testBit b.val

@[expose] public def Request (q : Resources) (source : A → Bits)
    (m : A → Oracle.Move) : Prop :=
  Available source 3 (fun u => (m u).tag) ∧
  Available source (q.endpoint.log2 + 1) (fun u => (m u).index) ∧
  Packet source 146 (fun u => (m u).left)

private theorem word {source : A → Bits} {width : Nat} {val : A → Nat}
    (has : Available source width val) (fits : ∀ u, val u < 2^width) :
    ∃ v : Vector Nat width, ∀ u, readNat (source u) v.toList = val u := by
  refine ⟨Vector.ofFn (fun j => (has j).choose),?_⟩
  intro u
  apply Lookup.read_exact
  · rw [Vector.length_toList]; exact fits u
  intro i hi
  have lt : i < width := by rwa [Vector.length_toList] at hi
  rw [Vector.getElem_toList,Vector.getElem_ofFn]
  exact (has ⟨i,lt⟩).choose_spec u

private theorem packet {source : A → Bits} {capacity : Nat} {xs : A → Bytes}
    (has : Packet source capacity xs) (fits : ∀ u, (xs u).length ≤ capacity)
    (limit : capacity ≤ 65535) :
    ∃ (count : List Nat) (bytes : List (Vector Nat 8)),
      count.length ≤ 16 ∧ bytes.length = capacity ∧
      ∀ u, ((bytes.take (readNat (source u) count)).map
        (fun v => UInt8.ofNat (readNat (source u) v.toList))) = xs u := by
  obtain ⟨count,eq⟩ := word has.1 (fun u => by have := fits u; omega)
  let data := fun j : Fin capacity => Vector.ofFn (fun b => (has.2 j b).choose)
  refine ⟨count.toList,List.ofFn data,by simp only [Vector.length_toList,Nat.le_refl],List.length_ofFn,?_⟩
  intro u
  rw [eq u]
  apply List.ext_getElem
  · rw [List.length_map,List.length_take,List.length_ofFn,Nat.min_eq_left (fits u)]
  intro j hj hj'
  rw [List.getElem_map,List.getElem_take,List.getElem_ofFn]
  apply Eq.trans _ (UInt8.ofNat_toNat (x := (xs u)[j]))
  apply congrArg UInt8.ofNat
  apply Lookup.read_exact
  · rw [Vector.length_toList]; exact UInt8.toNat_lt _
  intro b hb
  rw [Vector.length_toList] at hb
  simp only [data,Vector.getElem_toList,Vector.getElem_ofFn]
  exact (has.2 ⟨j,Nat.lt_of_lt_of_le hj' (fits u)⟩ ⟨b,hb⟩).choose_spec u hj'

private theorem request_fields {source : A → Bits} (has : Request q source m)
    (fits : ∀ u, Compact q (m u)) :
    ∃ o : Outputs q, o.payload.length ≤ 146 ∧
      ∀ u, readNat (source u) o.tag.toList = (m u).tag ∧
        readNat (source u) o.index = (m u).index ∧
        Oracle.payload (source u) (o.source r) = (m u).left := by
  obtain ⟨tag,eqTag⟩ := word has.1 (fun u => (fits u).1)
  obtain ⟨idx,eqIdx⟩ := word has.2.1 (fun u =>
    Nat.lt_of_le_of_lt (fits u).2.1 Nat.lt_log2_self)
  obtain ⟨count,bytes,len,cap,eq⟩ := packet has.2.2 (fun u => (fits u).2.2.1) (by decide)
  let o : Outputs q := ⟨tag,idx.toList,count,bytes,by simp only [Vector.length_toList,Nat.le_refl],len,by omega⟩
  exact ⟨o,Nat.le_of_eq cap,fun u => ⟨eqTag u,eqIdx u,eq u⟩⟩

public theorem make_query (has : Request q (lines r pins input) m)
    (fits : ∀ u, Compact q (m u))
    (size : ∀ u, (input u).length ≤ q.endpoint*q.endpoint) :
    ∃ ask : Ask q, ∀ u, Oracle.eval (ask.query r) (input u) = m u := by
  obtain ⟨o,short,good⟩ := request_fields (r := r) has fits
  refine ⟨⟨o,short,pins⟩,?_⟩
  intro u
  obtain ⟨tag,index,msg⟩ := good u
  have clear : Oracle.payload (gates (input u) blank.code) blank = [] := rfl
  simp only [Ask.query,Oracle.eval,clear,Registers.payload_eq]
  simp only [Outputs.compile,
    Vector.toList_map,Registers.read_eq,clip_read _ _ (size u)]
  unfold lines at tag index msg
  rw [tag,index,msg,← (fits u).2.2.2]

public theorem make_answer {s : Round} {more : List Nat}
    (first : Request q (lines r pins input) m)
    (second : Packet (lines s more input) 65535 (fun u => (m u).right))
    (fits : ∀ u, (m u).tag < 8 ∧ (m u).index ≤ q.endpoint ∧
      (m u).left.length ≤ 146 ∧ (m u).right.length ≤ 65535)
    (size : ∀ u, (input u).length ≤ q.endpoint*q.endpoint)
    (pr : r.size ≤ l.work) (ps : s.size ≤ l.work) :
    ∃ left right : Output l q,
      ∀ u, Oracle.eval ⟨left.result,right.result⟩ (input u) = m u := by
  let msg := fun u => {m u with right := []}
  have head : Request q (lines r pins input) msg := first
  obtain ⟨a,_,good⟩ := request_fields (r := r) head
    (fun u => ⟨(fits u).1,(fits u).2.1,(fits u).2.2.1,rfl⟩)
  obtain ⟨count,bytes,len,cap,eq⟩ := packet second (fun u => (fits u).2.2.2) (by decide)
  let b : Outputs q := ⟨#v[0,0,0],[],count,bytes,Nat.zero_le _,len,Nat.le_of_eq cap⟩
  refine ⟨⟨r,pr,a,pins⟩,⟨s,ps,b,more⟩,?_⟩
  intro u
  obtain ⟨tag,index,left⟩ := good u
  have right : Oracle.payload (lines s more input u) (b.source s) = (m u).right := eq u
  change Oracle.eval (Registers.player r s a b (clip q.endpoint pins)
    (clip q.endpoint more)).final (input u) = _
  rw [Registers.compiled_output,clip_read _ _ (size u),clip_read _ _ (size u)]
  unfold lines at tag index left right
  simp only [output,tag,index,left,right,msg]

end TlsAuthentication.Foundations.Signatures.Order.Online
