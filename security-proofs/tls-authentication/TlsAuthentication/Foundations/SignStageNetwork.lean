module

public import TlsAuthentication.Foundations.SignSourceDispatch
public import TlsAuthentication.Foundations.LookupGates
import all TlsAuthentication.Foundations.LookupGates
import all TlsAuthentication.Foundations.Oracle
import all TlsAuthentication.Targets.Adversary

/-!
# The input wires needed by one network round

Each NAND gate prepends its result, so the input begins after the earlier
gates and the two constant wires. Collect just the external operands at
each stage, including the final reads for all packet bytes. Unused packet
capacity and repeated references are included in the bound.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit

variable {r : Round} {xs ys : Bits} {n i : Nat}

@[expose] public def externalWires (offset : Nat) (indices : List Nat) : List Nat :=
  indices.filterMap (fun i => if offset ≤ i then some (i-offset) else none)

@[expose] public def gateInputs : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | offset, g :: gs =>
    externalWires offset [g.1,g.2] ++ gateInputs (offset+1) gs

@[expose] public def outputWires (r : Round) : List Nat :=
  r.tag.toList ++ r.argument ++ r.count ++ r.packet.flatMap Vector.toList

@[expose] public def accesses (r : Round) : List Nat :=
  gateInputs 2 r.code ++ externalWires (2+r.code.length) (outputWires r)

private theorem external_length (offset : Nat) (indices : List Nat) :
    (externalWires offset indices).length ≤ indices.length :=
  List.length_filterMap_le _ _

private theorem inputs_length (offset : Nat) (code : List (Nat × Nat)) :
    (gateInputs offset code).length ≤ (code.flatMap (fun g => [g.1,g.2])).length := by
  induction code generalizing offset with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [gateInputs,List.length_append,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (external_length _ _) (ih _)

private theorem index_charge (is : List Nat) : 3*is.length ≤ indicesSize is := by
  unfold indicesSize
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have price : 3 ≤ (natBits i).length := by
      simp only [natBits,List.length_append,List.length_replicate,List.length_cons,
        List.length_nil,List.length_map,List.length_range]
      omega
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add price ih

public theorem accesses_charge (r : Round) : 3*(accesses r).length ≤ r.size := by
  have operands := inputs_length 2 r.code
  have out := external_length (2+r.code.length) (outputWires r)
  have code := index_charge (r.code.flatMap (fun g => [g.1,g.2]))
  have tag := index_charge r.tag.toList
  have arg := index_charge r.argument
  have count := index_charge r.count
  have packet := index_charge (r.packet.flatMap Vector.toList)
  simp only [accesses,outputWires,List.length_append,Round.size] at out ⊢
  omega

public theorem accesses_length (r : Round) : (accesses r).length ≤ r.size := by
  have := accesses_charge r
  omega

private def AlignedPast (xs ys : Bits) (offset : Nat) (left right : Bits) : Prop :=
  ∀ i, (offset ≤ i → wire xs (i-offset) = wire ys (i-offset)) →
    wire left i = wire right i

private theorem AlignedPast.read {left right : Bits} {is : List Nat}
    (aligned : AlignedPast xs ys n left right)
    (agree : ∀ j ∈ externalWires n is, wire xs j = wire ys j) (hi : i ∈ is) :
    wire left i = wire right i := by
  apply aligned i
  intro le
  exact agree _ (List.mem_filterMap.mpr ⟨i,hi,ite_eq_left le⟩)

private theorem AlignedPast.prepend {left right : Bits} {u v : Bool}
    (aligned : AlignedPast xs ys n left right) (same : u = v) :
    AlignedPast xs ys (n+1) (u :: left) (v :: right) := by
  intro i needed
  cases i with
  | zero => exact same
  | succ j =>
    apply aligned j
    intro le
    rw [show j+1-(n+1) = j-n by omega] at needed
    exact needed (Nat.succ_le_succ le)

private theorem AlignedPast.run {left right : Bits} {code : List (Nat × Nat)}
    (aligned : AlignedPast xs ys n left right)
    (agree : ∀ j ∈ gateInputs n code, wire xs j = wire ys j) :
    AlignedPast xs ys (n+code.length) (Authority.Lookup.run left code)
      (Authority.Lookup.run right code) := by
  induction code generalizing n left right with
  | nil => exact aligned
  | cons g gs ih =>
    rw [gateInputs] at agree
    have head : ∀ j ∈ externalWires n [g.1,g.2], wire xs j = wire ys j :=
      fun j hj => agree j (List.mem_append_left _ hj)
    have a := aligned.read head (i := g.1) List.mem_cons_self
    have b := aligned.read head (i := g.2) (List.mem_cons_of_mem _ List.mem_cons_self)
    have next : (!(wire left g.1 && wire left g.2)) = (!(wire right g.1 && wire right g.2)) := by
      rw [a,b]
    rw [List.length_cons,show n+(gs.length+1) = n+1+gs.length by omega]
    exact ih (aligned.prepend next) (fun j hj => agree j (List.mem_append_right _ hj))

public theorem round_wire (agree : ∀ j ∈ accesses r, wire xs j = wire ys j)
    (hi : i ∈ outputWires r) :
    wire (gates xs r.code) i = wire (gates ys r.code) i := by
  have start : AlignedPast xs ys 2 (false :: true :: xs) (false :: true :: ys) := by
    intro k needed
    match k with
    | 0 => rfl
    | 1 => rfl
    | j+2 => exact needed (by omega)
  have final := start.run (code := r.code) (fun j hj => agree j (List.mem_append_left _ hj))
  exact final.read (fun j hj => agree j (List.mem_append_right _ hj)) hi

public theorem tag_wire (agree : ∀ j ∈ accesses r, wire xs j = wire ys j)
    (hi : i ∈ r.tag.toList) :
    wire (gates xs r.code) i = wire (gates ys r.code) i :=
  round_wire agree (by simp only [outputWires,List.mem_append]; exact .inl (.inl (.inl hi)))

public theorem argument_wire (agree : ∀ j ∈ accesses r, wire xs j = wire ys j)
    (hi : i ∈ r.argument) :
    wire (gates xs r.code) i = wire (gates ys r.code) i :=
  round_wire agree (by simp only [outputWires,List.mem_append]; exact .inl (.inl (.inr hi)))

public theorem count_wire (agree : ∀ j ∈ accesses r, wire xs j = wire ys j)
    (hi : i ∈ r.count) :
    wire (gates xs r.code) i = wire (gates ys r.code) i :=
  round_wire agree (by simp only [outputWires,List.mem_append]; exact .inl (.inr hi))

public theorem packet_wire {byte : Vector Nat 8}
    (agree : ∀ j ∈ accesses r, wire xs j = wire ys j)
    (member : byte ∈ r.packet) (hi : i ∈ byte.toList) :
    wire (gates xs r.code) i = wire (gates ys r.code) i :=
  round_wire agree (List.mem_append_right _ (List.mem_flatMap.mpr ⟨byte,member,hi⟩))

private theorem read_indices {is : List Nat} (agree : ∀ i ∈ is, wire xs i = wire ys i) :
    readNat xs is = readNat ys is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have tail := ih (fun j hj => agree j (List.mem_cons_of_mem _ hj))
    simp only [readNat,List.foldr_cons,agree i List.mem_cons_self] at tail ⊢
    rw [tail]

public theorem round_count (agree : ∀ j ∈ accesses r, wire xs j = wire ys j) :
    readNat (gates xs r.code) r.count = readNat (gates ys r.code) r.count :=
  read_indices (fun _ hi => count_wire agree hi)

public theorem round_values (agree : ∀ i ∈ accesses r, wire xs i = wire ys i) :
    Source.control r xs = Source.control r ys ∧
    Source.index r xs = Source.index r ys ∧ Source.packet r xs = Source.packet r ys := by
  refine ⟨read_indices (fun _ hi => tag_wire agree hi),
    read_indices (fun _ hi => argument_wire agree hi),?_⟩
  rw [Source.packet,Source.packet,Oracle.payload,Oracle.payload,round_count agree]
  apply List.map_congr_left
  intro byte member
  apply congrArg UInt8.ofNat
  exact read_indices (fun _ hi => packet_wire agree (List.mem_of_mem_take member) hi)

end TlsAuthentication.Foundations.Signatures.Order.Observed
