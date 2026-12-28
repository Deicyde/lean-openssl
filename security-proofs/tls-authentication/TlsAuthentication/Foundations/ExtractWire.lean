module

public import TlsAuthentication.Foundations.PathIndex
public import TlsAuthentication.Foundations.Oracle
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all Endian

/-!
# Compiling a TLS certificate field into a zero-query oracle player

A replay circuit presents the entire Certificate body as a prefix of its
output bytes. All wiring is fixed before the input is sampled. The TLS
length is big-endian while the oracle reads little-endian bits, so the
three byte vectors are reversed without reversing the bits in each byte.
The packet consists of every subsequent byte vector. No new gates are
needed. Padding and later entries are harmless on successful field reads.
-/

namespace TlsAuthentication.Foundations.Authority.Extract
open Targets Circuit Spec.TlsConn Spec.Tlsext Spec.Endian

public structure Replay where
  code : List (Nat × Nat)
  packet : List (Vector Nat 8)

namespace Replay

@[expose] public def byte (bits : Bits) (v : Vector Nat 8) : UInt8 :=
  UInt8.ofNat (readNat bits v.toList)

@[expose] public def bytes (r : Replay) (input : Bits) : Bytes :=
  r.packet.map (byte (gates input r.code))

@[expose] public def count (r : Replay) (i : Nat) : List Nat :=
  ((r.packet.drop i).take 3).reverse.flatMap Vector.toList

@[expose] public def payloadWires (r : Replay) (i : Nat) : List (Vector Nat 8) :=
  (r.packet.drop i).drop 3

@[expose] public def player (r : Replay) (i : Nat) : Oracle.Player :=
  ⟨[], ⟨⟨r.code, #v[0,0,0], [], r.count i, r.payloadWires i⟩,
        ⟨[], #v[0,0,0], [], [], []⟩⟩⟩

private theorem read_bound (bits : Bits) (xs : List Nat) :
    readNat bits xs < 2^xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons i is ih =>
    change 2 * readNat bits is + (if wire bits i then 1 else 0) < 2^(is.length + 1)
    rw [Nat.pow_succ]
    split <;> omega

private theorem read_append (bits : Bits) (xs ys : List Nat) :
    readNat bits (xs ++ ys) = readNat bits xs + 2^xs.length * readNat bits ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm.trans (by rw [List.length_nil, Nat.pow_zero, Nat.one_mul]; rfl)
  | cons i is ih =>
    change 2 * readNat bits (is ++ ys) + (if wire bits i then 1 else 0) =
      2 * readNat bits is + (if wire bits i then 1 else 0) + 2^(is.length + 1) * readNat bits ys
    rw [ih, Nat.pow_succ, Nat.mul_comm (2^is.length) 2, Nat.mul_assoc]
    omega

private theorem read_octets (bits : Bits) (vs : List (Vector Nat 8)) :
    readNat bits (vs.flatMap Vector.toList) = leValue (vs.map (byte bits)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have bound := read_bound bits v.toList
    rw [Vector.length_toList] at bound
    rw [List.flatMap_cons, read_append, ih, Vector.length_toList, List.map_cons, leValue,
        byte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt bound]

public theorem read_count (r : Replay) (i : Nat) (input : Bits) :
    readNat (gates input r.code) (r.count i) =
      beValue (((r.bytes input).drop i).take 3) := by
  rw [count, read_octets, List.map_reverse, List.map_take, List.map_drop]
  rfl

private theorem on_decoded {xs rest : Bytes} {field : Vec UInt8 0 (2^24-1)}
    (decoded : Codec.decode xs = some (field, rest)) :
    (xs.drop 3).take (beValue (xs.take 3)) = field.items := by
  change Vec.decode xs = some (field, rest) at decoded
  have width : lengthFieldWidth (2^24-1) = 3 := by decide +kernel
  simp only [Vec.decode, width] at decoded
  split at decoded
  · split at decoded
    · rename_i items read
      split at decoded
      · cases decoded
        have eq := (LawfulCodec.decodeAll_eq_some_iff _ _).mp read
        exact eq.symm.trans (List.flatMap_singleton' _)
      · cases decoded
    · cases decoded
  · cases decoded

/-- A correct body prefix suffices, even if later replay wires contain
arbitrary values. This statement makes no claim about invalid offsets. -/
public theorem correct (r : Replay) (i : Nat) (input : Bits) {body : Bytes}
    (covered : body <+: r.bytes input) {field : Vec UInt8 0 (2^24-1)} {rest : Bytes}
    (decoded : Codec.decode (body.drop i) = some (field, rest)) :
    (Oracle.run (r.player i) input (fun _ _ => ((), [])) ()).2.left = candidateAt body i := by
  have read : Codec.encode field ++ rest = body.drop i :=
    (LawfulCodec.decode_eq_some_iff _ _ _).mp decoded
  have inside : i ≤ body.length := by
    by_cases h : i ≤ body.length
    · exact h
    rw [List.drop_eq_nil_of_le (by omega)] at read
    exact (LawfulCodec.encode_ne_nil field (List.append_eq_nil_iff.mp read).1).elim
  obtain ⟨pad, hpad⟩ := covered
  have extended : Codec.decode ((r.bytes input).drop i) = some (field, rest ++ pad) := by
    apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
    rw [← hpad, List.drop_append_of_le_length inside, ← read, List.append_assoc]
  rw [candidateAt, decoded]
  change ((r.payloadWires i).take (readNat (gates input r.code) (r.count i))).map
      (byte (gates input r.code)) = field.items
  rw [read_count, List.map_take, payloadWires, List.map_drop, List.map_drop]
  exact on_decoded extended

public theorem correct_of_nonempty (r : Replay) (i : Nat) (input : Bits) {body : Bytes}
    (covered : body <+: r.bytes input) (valid : candidateAt body i ≠ []) :
    (Oracle.run (r.player i) input (fun _ _ => ((), [])) ()).2.left = candidateAt body i := by
  unfold candidateAt at valid
  split at valid
  · rename_i field rest decoded
    exact r.correct i input covered decoded
  · exact (valid rfl).elim

end Replay
end TlsAuthentication.Foundations.Authority.Extract
