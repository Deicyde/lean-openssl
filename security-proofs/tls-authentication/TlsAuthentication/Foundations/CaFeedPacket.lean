module

public import TlsAuthentication.Foundations.CaGateStack
public import TlsAuthentication.Foundations.CaExactVisible
import all TlsAuthentication.Foundations.ExtractWire
import all TlsAuthentication.Foundations.Resources

/-!
# Packet bits from a network round

The low bit of each byte comes first. A round counts whole bytes while
its flattened packet wires count bits. Taking eight times the byte count
from those wires therefore recovers exactly the payload, including when
the reported count exceeds the packet capacity.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Exact

private theorem read_bit (xs : Bits) (indices : List Nat) (j : Nat) (hj : j < indices.length) :
    wire xs indices[j] = (readNat xs indices).testBit j := by
  induction indices generalizing j with
  | nil => contradiction
  | cons i is ih =>
    cases j with
    | zero =>
      change wire xs i = (2*readNat xs is + if wire xs i then 1 else 0).testBit 0
      rw [Nat.testBit_zero]
      cases wire xs i <;> simp <;> omega
    | succ j =>
      rw [List.getElem_cons_succ,ih j (Nat.lt_of_succ_lt_succ hj),← Nat.testBit_div_two]
      apply congrArg (fun n : Nat => n.testBit j)
      change _ = (2*readNat xs is + if wire xs i then 1 else 0) / 2
      split <;> omega

private theorem byte_pins (registers : Bits) (byte : Vector Nat 8) :
    byte.toList.map (wire registers) =
      (List.range 8).map (UInt8.ofNat (readNat registers byte.toList)).toNat.testBit := by
  have small := Extract.Replay.read_bound registers byte.toList
  rw [Vector.length_toList] at small
  rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt small]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_range]
  exact read_bit registers byte.toList i (by simpa only [List.length_map] using hi)

public theorem packet_pins (round : Round) (registers : Bits) (k : Nat) :
    ((round.packet.take k).flatMap Vector.toList).map (wire registers) =
      rawBits ((round.packet.take k).map fun byte => UInt8.ofNat (readNat registers byte.toList)) := by
  unfold rawBits
  induction round.packet.take k with
  | nil => rfl
  | cons byte rest ih => rw [List.flatMap_cons,List.map_append,byte_pins,ih,List.map_cons,List.flatMap_cons]

/-- Retain the packet count in bytes for the endpoint's input wiring. -/
@[expose] public def roundCode (round : Round) : Cost.Code :=
  ⟨round.code,round.count,round.packet.flatMap Vector.toList⟩

public theorem roundCode_size (round : Round) : (roundCode round).size ≤ round.size := by
  simp only [Cost.Code.size,roundCode,Round.size]
  omega

public theorem relocated_packet_pins (round : Round) (pins : List Nat) (input : Bits) (k : Nat) :
    (((round.packet.take k).flatMap Vector.toList).map (atGate pins round.code.length)).map
      (wire (gates input (relocated (roundCode round) pins).gates)) =
    rawBits ((round.packet.take k).map fun byte =>
      UInt8.ofNat (readNat (gates (pins.map (wire (gates input []))) round.code) byte.toList)) := by
  rw [← packet_pins,List.map_map]
  exact List.map_congr_left fun i _ => relocated_wire (roundCode round) pins input i

public theorem stack_packet_pins (round : Round) (earlier : List (Nat × Nat)) (pins : List Nat)
    (input : Bits) (k : Nat) :
    (((round.packet.take k).flatMap Vector.toList).map
        (atGate (pins.map (· + 2)) round.code.length)).map
      (wire (gates input (stack earlier (roundCode round) pins).gates)) =
    rawBits ((round.packet.take k).map fun byte =>
      UInt8.ofNat (readNat (gates (pins.map (wire (gates input earlier))) round.code) byte.toList)) := by
  rw [← packet_pins,List.map_map]
  exact List.map_congr_left fun i _ => stack_wire earlier (roundCode round) pins input i

private theorem take_bytes (packet : List (Vector Nat 8)) (k : Nat) :
    (packet.flatMap Vector.toList).take (8 * k) = (packet.take k).flatMap Vector.toList := by
  induction packet generalizing k with
  | nil => simp
  | cons b bs ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.flatMap_cons,List.take_append,List.take_of_length_le
        (by rw [Vector.length_toList]; omega),Vector.length_toList,Nat.mul_succ,
        Nat.add_sub_cancel,ih,List.take_succ_cons,List.flatMap_cons]

public theorem relocated_payload_pins (round : Round) (pins : List Nat) (input : Bits) :
    let r := relocated (roundCode round) pins
    let regs := gates input r.gates
    (r.out.take (8 * readNat regs r.count)).map (wire regs) =
      rawBits (Oracle.payload (gates (pins.map (wire (gates input []))) round.code) round) := by
  dsimp only
  change ((((round.packet.flatMap Vector.toList).map (atGate pins round.code.length))).take
    (8 * readNat (gates input (relocated (roundCode round) pins).gates)
      (round.count.map (atGate pins (roundCode round).gates.length)))).map _ = _
  rw [relocated_read,← List.map_take,take_bytes]
  exact relocated_packet_pins round pins input _

public theorem stack_payload_pins (round : Round) (earlier : List (Nat × Nat)) (pins : List Nat)
    (input : Bits) :
    let r := stack earlier (roundCode round) pins
    let regs := gates input r.gates
    (r.out.take (8 * readNat regs r.count)).map (wire regs) =
      rawBits (Oracle.payload (gates (pins.map (wire (gates input earlier))) round.code) round) := by
  dsimp only
  change (((round.packet.flatMap Vector.toList).map
    (atGate (pins.map (· + 2)) round.code.length)).take
    (8 * readNat (gates input (stack earlier (roundCode round) pins).gates)
      (round.count.map (atGate (pins.map (· + 2)) (roundCode round).gates.length)))).map _ = _
  rw [stack_read,← List.map_take,take_bytes]
  exact stack_packet_pins round earlier pins input _

private theorem payload_length_take (round : Round) (regs : Bits) :
    round.packet.take (Oracle.payload regs round).length =
      round.packet.take (readNat regs round.count) := by
  rw [Oracle.payload,List.length_map,List.length_take]
  by_cases short : round.packet.length ≤ readNat regs round.count
  · rw [Nat.min_eq_right short,List.take_length,List.take_of_length_le short]
  rw [Nat.min_eq_left (by omega)]

public theorem relocated_payload_length_pins (round : Round) (pins : List Nat) (input : Bits) :
    let r := relocated (roundCode round) pins
    let regs := gates input r.gates
    let originalRegs := gates (pins.map (wire (gates input []))) round.code
    (r.out.take (8 * (Oracle.payload originalRegs round).length)).map (wire regs) =
      rawBits (Oracle.payload originalRegs round) := by
  dsimp only
  change (((round.packet.flatMap Vector.toList).map (atGate pins round.code.length)).take
    (8 * (Oracle.payload (gates (pins.map (wire (gates input []))) round.code) round).length)).map _ = _
  rw [← List.map_take,take_bytes,payload_length_take]
  exact relocated_packet_pins round pins input _

public theorem stack_payload_length_pins (round : Round) (earlier : List (Nat × Nat))
    (pins : List Nat) (input : Bits) :
    let r := stack earlier (roundCode round) pins
    let regs := gates input r.gates
    let originalRegs := gates (pins.map (wire (gates input earlier))) round.code
    (r.out.take (8 * (Oracle.payload originalRegs round).length)).map (wire regs) =
      rawBits (Oracle.payload originalRegs round) := by
  dsimp only
  change (((round.packet.flatMap Vector.toList).map
    (atGate (pins.map (· + 2)) round.code.length)).take
    (8 * (Oracle.payload (gates (pins.map (wire (gates input earlier))) round.code) round).length)).map
    _ = _
  rw [← List.map_take,take_bytes,payload_length_take]
  exact stack_packet_pins round earlier pins input _

end TlsAuthentication.Foundations.Authority.Machine
