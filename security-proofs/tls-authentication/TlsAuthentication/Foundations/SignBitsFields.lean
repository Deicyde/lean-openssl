module

public import TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.LookupBytes

/-! # Variable-length fields of the signing player

A bit past the used length has no required value. The input can include
the result of an arbitrary common computation. All of its gates and every
read needed for the individual output bits are charged.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

variable {A : Type} {input : A → Bits} {n : Nat}

public structure Bit (A : Type) where
  check : A → Prop
  value : A → Bool

@[expose] public def digits (w : Nat) (f : A → Nat) : List (Bit A) :=
  List.ofFn (fun i : Fin w => ⟨fun _ => True,fun u => (f u).testBit i.val⟩)

@[expose] public def octet (f : A → Bytes) (j b : Nat) : Bit A :=
  ⟨fun u => j < (f u).length,fun u => ((f u)[j]?.getD 0).toNat.testBit b⟩

@[expose] public def bytes (w : Nat) (f : A → Bytes) : List (Bit A) :=
  digits 16 (fun u => (f u).length) ++
    (List.range w).flatMap (fun j => (List.range 8).map (octet f j))

@[expose] public def left (q : Resources) (m : A → Oracle.Move) :=
  digits 3 (fun u => (m u).tag) ++ digits (q.endpoint.log2+1) (fun u => (m u).index) ++
    bytes 146 (fun u => (m u).left)

@[expose] public def right (w : Nat) (m : A → Oracle.Move) :=
  bytes w (fun u => (m u).right)

@[expose] public def Visible (source : A → Bits) (cols : List (Bit A)) :=
  ∀ f ∈ cols, ∃ j, ∀ u, f.check u → wire (source u) j = f.value u

@[expose] public def Simple (source : A → Bits) (cols : List (Bit A)) (depth : Nat) :=
  ∀ f ∈ cols, Reads source f.value depth f.check

private theorem build {acc : A → Bits} (seen : Includes input acc)
    (cols : List (Bit A)) (easy : Simple input cols n) :
    ∃ code : Code, code.length ≤ gatesFor n * cols.length ∧
      Visible (fun u => Authority.Lookup.run (acc u) code) cols := by
  induction cols generalizing acc with
  | nil => exact ⟨[],Nat.zero_le _,fun _ h => by contradiction⟩
  | cons f fs ih =>
    obtain ⟨a,j,la,hj⟩ := make (easy f List.mem_cons_self) seen
    obtain ⟨b,lb,hb⟩ := ih (seen.more a) (fun _ h => easy _ (List.mem_cons_of_mem _ h))
    refine ⟨a ++ b,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.mul_succ]; omega
    simp only [run_append]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact ⟨b.length + j,fun u hu => (wire_after _ _ _).trans (hj u hu)⟩
    exact hb g h

public theorem compute (base : Code) {cols : List (Bit A)}
    (easy : Simple (fun u => gates (input u) base) cols n) :
    ∃ code : Code, code.length ≤ base.length + gatesFor n * cols.length ∧
      Visible (fun u => gates (input u) code) cols := by
  have seen : Includes (fun u => gates (input u) base) (fun u => gates (input u) base) := by
    rintro (_|_|i)
    · exact ⟨base.length+0,fun u => wire_after (false :: true :: input u) base 0⟩
    · exact ⟨base.length+1,fun u => wire_after (false :: true :: input u) base 1⟩
    · exact ⟨i,fun u => rfl⟩
  obtain ⟨code,len,out⟩ := build seen cols easy
  refine ⟨base ++ code,by rw [List.length_append]; omega,?_⟩
  have eq (u : A) : gates (input u) (base ++ code) =
      Authority.Lookup.run (gates (input u) base) code := run_append _ _ _
  simp only [eq]
  exact out

private theorem read_digits {w : Nat} {f : A → Nat} (h : Visible input (digits w f)) :
    Online.Available input w f := by
  intro i
  have mem : (⟨fun _ => True,fun u => (f u).testBit i.val⟩ : Bit A) ∈ digits w f :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨j,eq⟩ := h _ mem
  exact ⟨j,fun u => eq u trivial⟩

private theorem read_bytes {w : Nat} {f : A → Bytes} (h : Visible input (bytes w f)) :
    Online.Packet input w f := by
  refine ⟨read_digits (fun x hx => h x (List.mem_append_left _ hx)),?_⟩
  intro j b
  obtain ⟨i,ok⟩ := h (octet f j.val b.val) (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,
      List.mem_map.mpr ⟨b.val,List.mem_range.mpr b.isLt,rfl⟩⟩))
  refine ⟨i,fun u hu => ?_⟩
  simpa only [octet,List.getElem?_eq_getElem hu,Option.getD_some] using ok u hu


public theorem bytes_length (w : Nat) (f : A → Bytes) :
    (bytes w f).length = 16+8*w := by
  have aux (js : List Nat) :
      (js.flatMap fun j => (List.range 8).map (octet f j)).length = 8 * js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [bytes,List.length_append,aux,List.length_range,digits,List.length_ofFn]

@[expose] public def headCount (n : Nat) := 1188+n.log2
@[expose] public def tailCount (w : Nat) := 19+8*w

public theorem left_length (q : Resources) (m : A → Oracle.Move) :
    (left q m).length = headCount q.endpoint := by
  simp only [left,List.length_append,bytes_length,digits,List.length_ofFn,headCount]
  omega

variable {q : Resources} {m : A → Oracle.Move} {code : Code} {w : Nat}

public theorem head_round (h : Visible (fun u => gates (input u) code) (left q m))
    (small : ∀ u, (m u).tag < 8 ∧ (m u).index ≤ q.endpoint ∧ (m u).left.length ≤ 146) :
    ∃ r : Round, r.code = code ∧ fields r ≤ headCount q.endpoint ∧
      ∀ u, let regs := gates (input u) r.code
           readNat regs r.tag.toList = (m u).tag ∧ readNat regs r.argument = (m u).index ∧
           Oracle.payload regs r = (m u).left := by
  have src : Online.Request q (fun u => gates (input u) code) m :=
    ⟨read_digits (fun x hx => h x (List.mem_append_left _ (List.mem_append_left _ hx))),
     read_digits (fun x hx => h x (List.mem_append_left _ (List.mem_append_right _ hx))),
     read_bytes (fun x hx => h x (List.mem_append_right _ hx))⟩
  obtain ⟨tag,one⟩ := Online.word src.1 (fun u => (small u).1)
  obtain ⟨arg,two⟩ := Online.word src.2.1 (fun u =>
    Nat.lt_of_le_of_lt (small u).2.1 Nat.lt_log2_self)
  obtain ⟨count,payload,len,cap,three⟩ := Online.packet src.2.2 (fun u => (small u).2.2) (by decide)
  refine ⟨⟨code,tag,arg.toList,count,payload⟩,rfl,?_,fun u => ⟨one u,two u,three u⟩⟩
  simp only [fields,headCount,cap,Vector.length_toList]
  omega

public theorem tail_round (h : Visible (fun u => gates (input u) code) (right w m))
    (small : ∀ u, (m u).right.length ≤ w) (max : w ≤ 65535) :
    ∃ r : Round, r.code = code ∧ fields r ≤ tailCount w ∧
      ∀ u, Oracle.payload (gates (input u) r.code) r = (m u).right := by
  obtain ⟨count,payload,len,cap,ok⟩ := Online.packet (read_bytes h) small max
  refine ⟨⟨code,#v[0,0,0],[],count,payload⟩,rfl,?_,ok⟩
  simp only [fields,tailCount,cap,List.length_nil]
  omega

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
