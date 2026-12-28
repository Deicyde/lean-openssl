module

public import TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.ExtractWire
import all Endian
import all EndianTheorems

/-!
# Encoding variable oracle outputs in two bounded byte prefixes

The tag is the low three bits of the first byte. The index and length
fields are little endian, in the order read by the original oracle.
The readback proof permits arbitrary padding after the payload.
-/

namespace TlsAuthentication.Foundations.Oracle.Packed
open Targets Circuit Authority.Extract Spec.Endian

@[expose] public def field (w n : Nat) : Bytes :=
  leFixedBytes w ⟨n % (UInt8.size^w), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

public theorem field_len (w n : Nat) : (field w n).length = w := length_leFixedBytes _ _

public theorem field_value {w n : Nat} (h : n < UInt8.size^w) : leValue (field w n) = n := by
  rw [field,leValue_leFixedBytes]
  exact Nat.mod_eq_of_lt h

@[expose] public def encode (w tag index : Nat) (payload : Bytes) : Bytes :=
  UInt8.ofNat tag :: (field w index ++ (field 2 payload.length ++ payload))

public theorem encode_length (w tag index : Nat) (bs : Bytes) :
    (encode w tag index bs).length = w + 3 + bs.length := by
  simp only [encode,List.length_cons,List.length_append,field_len]
  omega

/-- Read an arbitrary byte range as an integer without any length
or validity condition on the surrounding buffer. -/
public theorem read_slice (r : Replay) (input : Bits) (offset width : Nat) :
    readNat (gates input r.code) (((r.packet.drop offset).take width).flatMap Vector.toList) =
      leValue (((r.bytes input).drop offset).take width) := by
  rw [Replay.read_octets,List.map_take,List.map_drop]
  rfl

public theorem low_tag (bits : Bits) (v : Vector Nat 8) {tag : Nat}
    (bound : tag < 8) (first : Replay.byte bits v = UInt8.ofNat tag) :
    readNat bits (#v[v[0],v[1],v[2]] : Vector Nat 3).toList = tag := by
  have full := congrArg UInt8.toNat first
  have small := Replay.read_bound bits v.toList
  rw [Vector.length_toList] at small
  rw [Replay.byte, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : tag < 256)] at full
  have slice : v.toList.take 3 = (#v[v[0],v[1],v[2]] : Vector Nat 3).toList := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      rw [List.getElem_take,Vector.getElem_toList,Vector.getElem_toList]
      rw [Vector.length_toList] at hk
      match j with
      | 0 | 1 | 2 => rfl
      | _+3 => omega
  rw [← List.take_append_drop 3 v.toList, Replay.read_append, slice, Vector.length_toList] at full
  have top := Replay.read_bound bits (#v[v[0],v[1],v[2]] : Vector Nat 3).toList
  rw [Vector.length_toList] at top
  omega

end TlsAuthentication.Foundations.Oracle.Packed
