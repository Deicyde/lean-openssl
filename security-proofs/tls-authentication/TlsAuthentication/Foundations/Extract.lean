module

public import TlsAuthentication.Foundations.ExtractWire

/-!
# Cost of the compiled zero-query player

The header and payload use disjoint parts of the replay's byte wires.
Even when an offset falls outside the packet, the same uniform bound
charges every operand, every wire address and both instruction halves.
-/

namespace TlsAuthentication.Foundations.Authority.Extract.Replay
open Targets Circuit Spec.TlsConn

/-- Exact terminal description length. All operands of the replay gates
are charged even if a particular offset never reads their results. -/
@[expose] public def work (r : Replay) (i : Nat) : Nat :=
  indicesSize (r.code.flatMap fun p => [p.1,p.2]) +
  indicesSize (r.count i) + indicesSize ((r.payloadWires i).flatMap Vector.toList) + 43

/-- The replay's gate and byte-wire descriptions, each with one length prefix. -/
@[expose] public def size (r : Replay) : Nat :=
  indicesSize (r.code.flatMap fun p => [p.1,p.2]) + indicesSize (r.packet.flatMap Vector.toList)

public theorem final_size (r : Replay) (i : Nat) :
    (r.player i).final.size = r.work i := by
  have tag : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := by decide +kernel
  have empty : indicesSize [] = 3 := rfl
  simp only [player, Oracle.Instruction.size, Circuit.Round.size, List.flatMap_nil, tag, empty, work]
  omega

public theorem eligible {l : Limits} (r : Replay) (i : Nat) (budget : r.work i ≤ l.work) :
    Oracle.Eligible l (r.player i) := by
  refine ⟨Nat.zero_le _, ?_⟩
  change 0 + (r.player i).final.size ≤ l.work
  rwa [Nat.zero_add, final_size]

private theorem bits_mono {a b : Nat} (h : a ≤ b) :
    (natBits a).length ≤ (natBits b).length := by
  have le : a.log2 ≤ b.log2 := by
    by_cases az : a = 0
    · subst a; exact Nat.zero_le _
    · exact (Nat.le_log2 (by omega : b ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le az) h)
  simp only [natBits, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_map, List.length_range]
  omega

private theorem flat_length (vs : List (Vector Nat 8)) :
    (vs.flatMap Vector.toList).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, Vector.length_toList, ih, List.length_cons]
    omega

private def charges (vs : List (Vector Nat 8)) : Nat :=
  ((vs.flatMap Vector.toList).map (fun n => (natBits n).length)).sum

private theorem charges_append (xs ys : List (Vector Nat 8)) :
    charges (xs ++ ys) = charges xs + charges ys := by
  rw [charges, List.flatMap_append, List.map_append, List.sum_append]
  rfl

private theorem charges_reverse (xs : List (Vector Nat 8)) :
    charges xs.reverse = charges xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change charges (x :: xs).reverse = charges ([x] ++ xs)
    rw [List.reverse_cons, charges_append, charges_append, ih, Nat.add_comm]

private theorem charges_cut (xs : List (Vector Nat 8)) (i : Nat) :
    charges (xs.take i) + charges (xs.drop i) = charges xs := by
  rw [← charges_append, List.take_append_drop]

/-- Every player fits the same budget. The three-byte count costs at most
11 more bits for its length prefix. The empty outputs and both tags cost 43. -/
public theorem work_le (r : Replay) (i : Nat) : r.work i ≤ r.size + 54 := by
  have left : (natBits (r.count i).length).length ≤ 11 := by
    have bound : (r.count i).length ≤ 24 := by
      rw [count, flat_length, List.length_reverse, List.length_take]
      omega
    exact bits_mono (b := 24) bound
  have right : (natBits ((r.payloadWires i).flatMap Vector.toList).length).length ≤
      (natBits (r.packet.flatMap Vector.toList).length).length := by
    apply bits_mono
    rw [payloadWires, flat_length, flat_length, List.length_drop, List.length_drop]
    omega
  have split : charges ((r.packet.drop i).take 3).reverse +
      charges (r.payloadWires i) ≤ charges r.packet := by
    rw [charges_reverse, payloadWires, charges_cut]
    have := charges_cut r.packet i
    omega
  unfold charges at split
  unfold work size indicesSize count at *
  omega

public theorem eligible_of_size {l : Limits} (r : Replay) (i : Nat)
    (budget : r.size + 54 ≤ l.work) : Oracle.Eligible l (r.player i) :=
  r.eligible i (Nat.le_trans (r.work_le i) budget)

end TlsAuthentication.Foundations.Authority.Extract.Replay
