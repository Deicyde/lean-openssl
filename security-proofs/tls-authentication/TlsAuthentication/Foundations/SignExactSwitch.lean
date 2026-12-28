module

public import TlsAuthentication.Foundations.SignExactLiteral
import all TlsAuthentication.Foundations.LookupBytes
import all TlsAuthentication.Foundations.Extract

/-!
# Two-way selection with a fixed description charge

Two NAND gates put the selected input bit, its complement, false and
true at addresses zero through three. Each output bit selects one of
these four addresses. The operator supports unrelated output lengths.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Switch
open Targets Circuit Authority Authority.Extract

@[expose] public def gatesFor (i : Nat) : List (Nat × Nat) := [(2+i,2+i),(0,0)]

@[expose] public def address (a b : Bool) : Nat :=
  if a then (if b then 3 else 1) else (if b then 0 else 2)

private theorem gate_bits (i : Nat) (x : Bits) :
    gates x (gatesFor i) = wire x i :: (!wire x i) :: false :: true :: x := by
  have eq : wire (false :: true :: x) (2+i) = wire x i := by
    rw [Nat.add_comm]
    rfl
  simp only [gates,gatesFor,List.foldl_cons,List.foldl_nil,eq,Bool.and_self]
  change (!(!wire x i)) :: _ = _
  rw [Bool.not_not]

private theorem selected (i : Nat) (x : Bits) (a b : Bool) :
    wire (gates x (gatesFor i)) (address a b) = if wire x i then b else a := by
  rw [gate_bits]
  cases wire x i <;> cases a <;> cases b <;> rfl

@[expose] public def byte (a b : UInt8) : Vector Nat 8 :=
  (Vector.range 8).map fun j => address (a.toNat.testBit j) (b.toNat.testBit j)

private theorem byte_eq (i : Nat) (x : Bits) (a b : UInt8) :
    Replay.byte (gates x (gatesFor i)) (byte a b) = if wire x i then b else a := by
  let target := if wire x i then b else a
  unfold Replay.byte
  refine Eq.trans (congrArg UInt8.ofNat ?_) (UInt8.ofNat_toNat (x := target))
  apply Lookup.read_exact
  · rw [Vector.length_toList]
    exact target.toNat_lt
  intro j hj
  simp only [byte,Vector.getElem_toList,Vector.getElem_map,Vector.getElem_range,selected,target]
  split <;> rfl

@[expose] public def replay (i n : Nat) (a b : Bytes) : Replay :=
  ⟨gatesFor i,(List.range n).map fun j => byte (a[j]?.getD 0) (b[j]?.getD 0)⟩

public theorem correct (i n : Nat) (a b : Bytes) (x : Bits)
    (len : (if wire x i then b else a).length ≤ n) :
    (if wire x i then b else a) <+: (replay i n a b).bytes x := by
  apply List.prefix_iff_getElem?.mpr
  intro j hj
  have inside := Nat.lt_of_lt_of_le hj len
  simp only [replay,Replay.bytes,List.getElem?_map,List.getElem?_range inside,
    Option.map_some,byte_eq]
  have sel : (if wire x i then b[j]?.getD 0 else a[j]?.getD 0) =
      ((if wire x i then b else a)[j]?.getD 0) := by split <;> rfl
  rw [sel,List.getElem?_eq_getElem hj,Option.getD_some]

private theorem bits (n : Nat) : (natBits n).length ≤ 2*n + 3 := by
  have le := Nat.log2_le_self n
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,List.length_map,List.length_range]
  omega

private theorem operands (i : Nat) :
    indicesSize ((gatesFor i).flatMap fun p => [p.1,p.2]) ≤ 4*i+30 := by
  have h := bits (2+i)
  change (natBits 4).length + ((natBits (2+i)).length + ((natBits (2+i)).length +
    ((natBits 0).length + ((natBits 0).length + 0)))) ≤ _
  rw [show (natBits 4).length = 7 by decide,show (natBits 0).length = 3 by decide]
  omega

private theorem indices (is : List Nat) (small : ∀ j ∈ is, j ≤ 3) :
    indicesSize is ≤ 7*is.length + 3 := by
  have costs : (is.map fun j => (natBits j).length).sum ≤ 5*is.length := by
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      have head : (natBits i).length ≤ 5 := Replay.bits_mono (b := 3) (small _ List.mem_cons_self)
      have tail := ih (fun j hj => small _ (List.mem_cons_of_mem i hj))
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  unfold indicesSize
  have len := bits is.length
  omega

public theorem size (i n : Nat) (a b : Bytes) : (replay i n a b).size ≤ 4*i + 56*n + 33 := by
  have small : ∀ j ∈ ((replay i n a b).packet.flatMap Vector.toList), j ≤ 3 := by
    intro j hj
    obtain ⟨v,hv,addr⟩ := List.mem_flatMap.mp hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,_,rfl⟩ := List.mem_iff_getElem.mp addr
    simp only [byte,Vector.getElem_toList,Vector.getElem_map,address]
    split <;> split <;> decide
  have c := indices _ small
  rw [Replay.flat_length] at c
  have len : (replay i n a b).packet.length = n := by simp [replay]
  rw [len] at c
  have op := operands i
  unfold Replay.size
  change indicesSize ((gatesFor i).flatMap fun p => [p.1,p.2]) + _ ≤ _
  omega

public theorem round_cost (k i n : Nat) (a b : Bytes) :
    (Oracle.Packed.round k (replay i n a b)).size ≤ 4*i + 56*n + 16*k + 61 := by
  have paid := Oracle.Packed.round_size_prefix k (replay i n a b)
  have code := size i n a b
  have header := bits (8*k)
  omega

end TlsAuthentication.Foundations.Signatures.Order.Switch
