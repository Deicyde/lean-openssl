module

public import TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.Extract

/-! # Packing a replay into one oracle round

The first byte provides three tag addresses. The following fields select
the argument, a two-byte count and the payload. Unused and missing fields
are accounted for even when the replay packet is shorter than the header.
-/

namespace TlsAuthentication.Foundations.Oracle.Packed
open Targets Circuit Authority.Extract

@[expose] public def tagWires (p : List (Vector Nat 8)) : Vector Nat 3 :=
  match p with
  | [] => #v[0,0,0]
  | v :: _ => #v[v[0],v[1],v[2]]

@[expose] public def round (width : Nat) (r : Replay) : Round :=
  ⟨r.code, tagWires r.packet, ((r.packet.drop 1).take width).flatMap Vector.toList,
    ((r.packet.drop (1+width)).take 2).flatMap Vector.toList, r.packet.drop (1+width+2)⟩

private theorem tag_prefix (v : Vector Nat 8) (tail : List (Vector Nat 8)) :
    (tagWires (v :: tail)).toList = v.toList.take 3 := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  have small : i < 3 := by simpa using hi
  rw [List.getElem_take, Vector.getElem_toList]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> rfl

private theorem tag_cost (p : List (Vector Nat 8)) :
    indicesSize (tagWires p).toList ≤ Replay.charges (p.take 1) + 14 := by
  cases p with
  | nil => decide +kernel
  | cons v vs =>
    have part := List.take_append_drop 3 v.toList
    have charge := congrArg (fun xs => (xs.map fun i => (natBits i).length).sum) part
    rw [List.map_append, List.sum_append] at charge
    unfold indicesSize
    rw [Vector.length_toList, tag_prefix]
    have size : (natBits 3).length = 5 := by decide +kernel
    simp only [Replay.charges, List.take_succ_cons, List.take_zero, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, size]
    omega

private theorem split_cost (p : List (Vector Nat 8)) (width : Nat) :
    Replay.charges (p.take 1) + Replay.charges ((p.drop 1).take width) +
      Replay.charges ((p.drop (1+width)).take 2) + Replay.charges (p.drop (1+width+2)) =
      Replay.charges p := by
  have head := Replay.charges_cut p 1
  have arg := Replay.charges_cut (p.drop 1) width
  have count := Replay.charges_cut (p.drop (1+width)) 2
  rw [List.drop_drop] at arg count
  omega

/-- Only the extra list prefixes and the possible default tag add to
the original charge. The three selected wire segments are disjoint. -/
public theorem round_size_prefix (width : Nat) (r : Replay) :
    (round width r).size ≤ r.size + (natBits (8*width)).length + 25 := by
  have argument : (natBits (((r.packet.drop 1).take width).flatMap Vector.toList).length).length ≤
      (natBits (8*width)).length := by
    apply Replay.bits_mono
    rw [Replay.flat_length, List.length_take]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have count : (natBits (((r.packet.drop (1+width)).take 2).flatMap Vector.toList).length).length ≤
      11 := by
    apply Replay.bits_mono (b := 16)
    rw [Replay.flat_length, List.length_take]
    exact Nat.mul_le_mul_left 8 (Nat.min_le_left _ _)
  have payload : (natBits ((r.packet.drop (1+width+2)).flatMap Vector.toList).length).length ≤
      (natBits (r.packet.flatMap Vector.toList).length).length := by
    apply Replay.bits_mono
    rw [Replay.flat_length, Replay.flat_length, List.length_drop]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have tag := tag_cost r.packet
  have total := split_cost r.packet width
  unfold Replay.charges at tag total
  simp only [round, Round.size, Replay.size, indicesSize] at tag ⊢
  omega

/-- Width-independent cost, including a packet too short to supply a tag. -/
public theorem round_size (width : Nat) (r : Replay) :
    (round width r).size ≤ 4 * r.size + 14 := by
  have bound (vs : List (Vector Nat 8)) (le : vs.length ≤ r.packet.length) :
      (natBits (vs.flatMap Vector.toList).length).length ≤
        (natBits (r.packet.flatMap Vector.toList).length).length := by
    apply Replay.bits_mono
    rw [Replay.flat_length, Replay.flat_length]
    exact Nat.mul_le_mul_left _ le
  have argument := bound ((r.packet.drop 1).take width) (by
    rw [List.length_take, List.length_drop]; omega)
  have count := bound ((r.packet.drop (1+width)).take 2) (by
    rw [List.length_take, List.length_drop]; omega)
  have payload := bound (r.packet.drop (1+width+2)) (by
    rw [List.length_drop]; omega)
  have tag := tag_cost r.packet
  have total := split_cost r.packet width
  unfold Replay.charges at tag total
  simp only [round, Round.size, Replay.size, indicesSize] at tag ⊢
  omega

end TlsAuthentication.Foundations.Oracle.Packed
