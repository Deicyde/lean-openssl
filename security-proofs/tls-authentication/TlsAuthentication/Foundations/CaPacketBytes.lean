module

public import TlsAuthentication.Foundations.CaPacketShift
import all TlsAuthentication.Foundations.ExtractWire

/-!
# Select a TLS field with a register-dependent offset

The 14 selectors are read from the same registers as the packet. A
fixed shifter brings the chosen byte to the start of the output and
preserves all following bytes up to the 16 KiB boundary. The existing
TLS length decoder then extracts a variable number of bytes.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Lookup Extract

public abbrev Offset := Vector Nat 14

@[expose] public def source (packet : List (Vector Nat 8)) (i : Nat) : Nat :=
  (packet[i / 8]?.getD (Vector.replicate 8 0))[i % 8]'(Nat.mod_lt _ (by decide))

@[expose] public def distance (r : Replay) (off : Offset) (input : Bits) :=
  readNat (gates input r.code) off.toList

@[expose] public def shifted (r : Replay) (off : Offset) : Replay :=
  ⟨r.code ++ barrel (8*16384) (source r.packet) 8 off.toList,
    (List.range 16384).map (addresses 4)⟩

private theorem read_same {xs ys : Bits} {is js : List Nat}
    (eq : is.map (wire xs) = js.map (wire ys)) : readNat xs is = readNat ys js := by
  induction is generalizing js with
  | nil =>
    cases js with
    | nil => rfl
    | cons => cases eq
  | cons i is ih =>
    cases js with
    | nil => cases eq
    | cons j js =>
      obtain ⟨same,tail⟩ := List.cons.inj eq
      change 2 * readNat xs is + (if wire xs i then 1 else 0) =
        2 * readNat ys js + (if wire ys j then 1 else 0)
      rw [same,ih tail]

private theorem source_eq (packet : List (Vector Nat 8)) (j i : Nat)
    (hj : j < packet.length) (hi : i < 8) :
    source packet (8*j+i) = packet[j][i] := by
  simp only [source,show (8*j+i)/8 = j by omega,show (8*j+i)%8 = i by omega,
    List.getElem?_eq_getElem hj,Option.getD_some]

private theorem byte_eq (r : Replay) (off : Offset) (input : Bits) (j : Nat)
    (inside : distance r off input + j < 16384)
    (cap : distance r off input + j < r.packet.length) :
    Replay.byte (gates input (shifted r off).code) (addresses 4 j) =
      Replay.byte (gates input r.code) r.packet[distance r off input + j] := by
  apply congrArg UInt8.ofNat
  apply read_same
  apply List.ext_getElem (by simp only [List.length_map,Vector.length_toList])
  intro i hi hi'
  have lt : i < 8 := by simpa only [List.length_map,Vector.length_toList] using hi
  simp only [List.getElem_map,Vector.getElem_toList,addresses,Vector.getElem_map,Vector.getElem_range]
  let before := gates input r.code
  have read := barrel_read before (8*16384) (source r.packet) 8 off.toList (8*j+i)
    (show 8*j+i+8*distance r off input < 8*16384 by omega)
  have ne : off.toList ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    rw [Vector.length_toList,List.length_nil] at len
    contradiction
  have place : layout (8*16384) (source r.packet) off.toList (8*j+i) = 4*(8*j+i) := by
    cases h : off.toList with
    | nil => exact (ne h).elim
    | cons s bits => rw [layout, Nat.min_eq_left (by omega)]
  change wire (run before _) _ = _ at read
  rw [place,show 8*j+i+8*readNat before off.toList = 8*(distance r off input + j)+i by
    unfold distance
    dsimp only [before]
    omega,source_eq _ _ _ cap lt] at read
  change wire (run (false :: true :: input) (r.code ++ _)) _ = _
  rw [run_append]
  exact read

public theorem shift_prefix (r : Replay) (off : Offset) (input : Bits) :
    ((r.bytes input).take 16384).drop (distance r off input) <+:
      (shifted r off).bytes input := by
  apply List.prefix_iff_getElem?.mpr
  intro j hj
  have range := hj
  simp only [Replay.bytes,List.length_drop,List.length_take,List.length_map] at range
  have pos : j < 16384 := by omega
  have cap : distance r off input + j < r.packet.length := by omega
  have inside : distance r off input + j < 16384 := by omega
  simp only [shifted,List.getElem?_map,List.getElem?_range pos,Option.map_some,Option.some.injEq,
    List.getElem_drop,List.getElem_take,Replay.bytes,List.getElem_map]
  exact byte_eq r off input j inside cap

public theorem answer (r : Replay) (off : Offset) (input : Bits)
    (ok : candidateAt ((r.bytes input).take 16384) (distance r off input) ≠ []) :
    (Oracle.run ((shifted r off).player 0) input (fun _ _ => ((), [])) ()).2.left =
      candidateAt ((r.bytes input).take 16384) (distance r off input) := by
  have eq : candidateAt (((r.bytes input).take 16384).drop (distance r off input)) 0 =
      candidateAt ((r.bytes input).take 16384) (distance r off input) := by
    rw [candidateAt,candidateAt,List.drop_zero]
  exact ((shifted r off).correct_of_nonempty 0 input (shift_prefix r off input)
    (eq ▸ ok)).trans eq

end TlsAuthentication.Foundations.Authority.Packet
