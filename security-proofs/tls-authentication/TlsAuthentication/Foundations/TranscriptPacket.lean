module

public import TlsAuthentication.Foundations.MoveTable
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.MoveRead
import all Endian

/-!
# Variable-length packets for whole transcripts

A transcript can contain several messages. Derive the length field
from the longest required packet. The length header is used only by
the circuit, and does not appear in the output of the original game.
-/

namespace TlsAuthentication.Foundations.Oracle.Packet
open Targets Circuit Composition Authority.Extract Packed

@[expose] public def header (n : Nat) := n.log2 + 1

private theorem fits {k n : Nat} (h : k ≤ n) : k < UInt8.size ^ header n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h Nat.lt_log2_self)
    (Nat.pow_le_pow_left (by decide : 2 ≤ UInt8.size) _)

@[expose] public def round (n : Nat) (r : Replay) : Round :=
  ⟨r.code,#v[0,0,0],[],(r.packet.take (header n)).flatMap Vector.toList,
    r.packet.drop (header n)⟩

@[expose] public def encode (n : Nat) (bs : Bytes) := field (header n) bs.length ++ bs

public theorem payload_eq {n : Nat} {r : Replay} {input : Bits} {bs : Bytes}
    (bound : bs.length ≤ n) (hit : encode n bs <+: r.bytes input) :
    payload (gates input (round n r).code) (round n r) = bs := by
  obtain ⟨pad,eq⟩ := hit
  rw [encode,List.append_assoc] at eq
  have count : readNat (gates input r.code) ((r.packet.take (header n)).flatMap Vector.toList)
      = bs.length := by
    have read := read_slice r input 0 (header n)
    rw [List.drop_zero,List.drop_zero,← eq,take_prefix (field_len _ _),field_value (fits bound)] at read
    exact read
  change ((r.packet.drop (header n)).take (readNat (gates input r.code)
    ((r.packet.take (header n)).flatMap Vector.toList))).map (Replay.byte (gates input r.code)) = bs
  rw [count,List.map_take,List.map_drop]
  change ((r.bytes input).drop (header n)).take bs.length = bs
  rw [← eq,drop_prefix (field_len _ _),List.take_left]

public theorem size_le (n : Nat) (r : Replay) :
    (round n r).size ≤ r.size + (natBits (8 * header n)).length + 17 := by
  have count : (natBits ((r.packet.take (header n)).flatMap Vector.toList).length).length ≤
      (natBits (8 * header n)).length := by
    apply Replay.bits_mono
    rw [Replay.flat_length,List.length_take]
    exact Nat.mul_le_mul_left 8 (Nat.min_le_left _ _)
  have suffix : (natBits ((r.packet.drop (header n)).flatMap Vector.toList).length).length ≤
      (natBits (r.packet.flatMap Vector.toList).length).length := by
    apply Replay.bits_mono
    rw [Replay.flat_length,Replay.flat_length,List.length_drop]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have tag : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := rfl
  have emp : indicesSize [] = 3 := rfl
  have split := Replay.charges_cut r.packet (header n)
  unfold Replay.charges at split
  rw [round,Round.size,Replay.size]
  simp only [tag,emp]
  unfold indicesSize
  omega

@[expose] public def cost (width n count : Nat) :=
  Packed.price width (header n + n) count + (natBits (8 * header n)).length + 17

variable {Ω : Type} {law : Law Ω} {input : Ω → Bits} {P : Ω → Prop}
  {width n : Nat} {out : Ω → Bytes}

/-- A single charged round recovers every requested byte on the whole
support. Both the selected value and its length may vary by input. -/
public theorem select (fitsInput : ∀ ω, law.support ω → (input ω).length ≤ width)
    (bound : ∀ ω, law.support ω → P ω → (out ω).length ≤ n)
    (stable : ∀ u v, law.support u → law.support v →
      (∀ j, wire (input u) j = wire (input v) j) → P u → P v → out u = out v) :
    ∃ c : Round, c.size ≤ cost width n (keys law input P).length ∧
      ∀ ω, law.support ω → P ω → payload (gates (input ω) c.code) c = out ω := by
  obtain ⟨r,bill,read⟩ := pack law input P width (header n + n) (fun ω => encode n (out ω))
    fitsInput (by
      intro ω hw hp
      rw [encode,List.length_append,field_len]
      exact Nat.add_le_add_left (bound ω hw hp) _)
    (fun u v hu hv same x y => by rw [stable u v hu hv same x y])
  exact ⟨round n r,Nat.le_trans (size_le n r)
    (Nat.add_le_add_right (Nat.add_le_add_right bill _) _),
    fun ω hw hp => payload_eq (bound ω hw hp) (read ω hw hp)⟩

end TlsAuthentication.Foundations.Oracle.Packet
