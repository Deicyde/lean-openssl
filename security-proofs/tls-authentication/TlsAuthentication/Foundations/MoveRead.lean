module

public import TlsAuthentication.Foundations.MovePacking
public import TlsAuthentication.Foundations.MoveSize
import all Endian

/-!
# Reading a bounded move from two packed replay circuits

The proof runs against the unchanged oracle interface. The left and
right packets may have different padding. The same input is delivered
to both circuits and the query list is empty.
-/

namespace TlsAuthentication.Foundations.Oracle.Packed
open Targets Circuit Authority.Extract Spec.Endian

private theorem drop_prefix {α : Type} {xs : List α} {k : Nat} (h : xs.length = k)
    (ys : List α) : (xs ++ ys).drop k = ys := by
  rw [← h,List.drop_left]

private theorem take_prefix {α : Type} {xs : List α} {k : Nat} (h : xs.length = k)
    (ys : List α) : (xs ++ ys).take k = xs := by
  rw [← h,List.take_left]

public theorem read_round (r : Replay) (input : Bits) (width tag index : Nat) (bs : Bytes)
    (ht : tag < 8) (hi : index < UInt8.size^width) (hlen : bs.length < 2^16)
    (hit : encode width tag index bs <+: r.bytes input) :
    let cmd := round width r
    let tape := gates input cmd.code
    readNat tape cmd.tag.toList = tag ∧ readNat tape cmd.argument = index ∧
    payload tape cmd = bs := by
  obtain ⟨pad,eq⟩ := hit
  have tail : (r.bytes input).drop 1 =
      field width index ++ (field 2 bs.length ++ (bs ++ pad)) := by
    rw [← eq,encode,List.cons_append,List.drop_one,List.tail_cons,List.append_assoc,List.append_assoc]
  have after : (r.bytes input).drop (1+width) = field 2 bs.length ++ (bs ++ pad) := by
    rw [← List.drop_drop,tail,drop_prefix (field_len _ _)]
  have count : readNat (gates input r.code) ((r.packet.drop (1+width) |>.take 2).flatMap
      Vector.toList) = bs.length := by
    rw [read_slice,after,take_prefix (field_len _ _),field_value hlen]
  refine ⟨?_,?_,?_⟩
  · change readNat (gates input r.code) (tagWires r.packet).toList = tag
    rw [encode,List.cons_append,Replay.bytes] at eq
    cases packet : r.packet with
    | nil => rw [packet,List.map_nil] at eq; contradiction
    | cons v vs =>
      rw [packet,List.map_cons] at eq
      exact low_tag _ v ht (List.cons.inj eq).1.symm
  · change readNat (gates input r.code) (((r.packet.drop 1).take width).flatMap Vector.toList) = index
    rw [read_slice,tail,take_prefix (field_len _ _),field_value hi]
  · change ((r.packet.drop (1+width+2)).take (readNat (gates input r.code)
      (((r.packet.drop (1+width)).take 2).flatMap Vector.toList))).map
        (Replay.byte (gates input r.code)) = bs
    rw [count,List.map_take,List.map_drop]
    change ((r.bytes input).drop (1+width+2)).take bs.length = bs
    rw [← List.drop_drop,after,drop_prefix (field_len _ _),List.take_left]

@[expose] public def player (width : Nat) (x y : Replay) : Player :=
  ⟨[],⟨round width x,round 0 y⟩⟩

public theorem run {X : Type} (width : Nat) (x y : Replay) (input : Bits)
    (step : X → Move → X × Bits) (s : X) (m : Move)
    (tag : m.tag < 8) (index : m.index < UInt8.size^width)
    (left : m.left.length < 2^16) (right : m.right.length < 2^16)
    (hx : encode width m.tag m.index m.left <+: x.bytes input)
    (hy : encode 0 0 0 m.right <+: y.bytes input) :
    Oracle.run (player width x y) input step s = (s,m) := by
  obtain ⟨ht,hi,hl⟩ := read_round x input width _ _ _ tag index left hx
  have hr := (read_round y input 0 0 0 _ (by decide) (by decide) right hy).2.2
  change (s, Move.mk (readNat (gates input (round width x).code) (round width x).tag.toList)
    (readNat (gates input (round width x).code) (round width x).argument)
    (payload (gates input (round width x).code) (round width x))
    (payload (gates input (round 0 y).code) (round 0 y))) = (s,m)
  rw [ht,hi,hl,hr]

end TlsAuthentication.Foundations.Oracle.Packed
