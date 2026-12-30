module

public import TlsAuthentication.Foundations.CaPacketDisplacement
public import TlsAuthentication.Foundations.SignWireCost
public import TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.CaPacketDisplacement
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.Resources

/-!
# Relocating a variable-length public circuit

The pins select an input from the original registers, including the
two constant wires. Every gate sees exactly the selected input at its
original local addresses. The count and output wires use the final
gate offset. Charge both output lists separately from the gate program.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Exact Signatures.Order.Registers

@[expose] public def relocated (c : Cost.Code) (pins : List Nat) : Cost.Code :=
  ⟨relocate pins 0 c.gates,c.count.map (atGate pins c.gates.length),
    c.out.map (atGate pins c.gates.length)⟩

public theorem relocated_length (c : Cost.Code) (pins : List Nat) :
    (relocated c pins).gates.length = c.gates.length :=
  Packet.length_relocate pins 0 c.gates

public theorem relocated_wire (c : Cost.Code) (pins : List Nat) (input : Bits) (i : Nat) :
    wire (gates input (relocated c pins).gates) (atGate pins c.gates.length i) =
      wire (gates (pins.map (wire (gates input []))) c.gates) i := by
  have same := Exact.run_eq pins 0 _ _ c.gates (Exact.start pins input) i
  rw [Nat.zero_add] at same
  exact same

public theorem relocated_read (c : Cost.Code) (pins : List Nat) (input : Bits) (idx : List Nat) :
    readNat (gates input (relocated c pins).gates) (idx.map (atGate pins c.gates.length)) =
      readNat (gates (pins.map (wire (gates input []))) c.gates) idx :=
  Exact.read_eq _ _ _ (relocated_wire c pins input) idx

public theorem relocated_eval (c : Cost.Code) (pins : List Nat) (input : Bits) :
    (relocated c pins).eval input = c.eval (pins.map (wire (gates input []))) := by
  rw [Cost.Code.eval,Cost.Code.eval]
  change ((c.out.map (atGate pins c.gates.length)).take
    (readNat (gates input (relocated c pins).gates)
      (c.count.map (atGate pins c.gates.length)))).map
    (wire (gates input (relocated c pins).gates)) = _
  rw [relocated_read,← List.map_take,List.map_map]
  exact List.map_congr_left fun i _ => relocated_wire c pins input i

variable {c : Cost.Code} {pins : List Nat} {n : Nat}

public theorem relocated_gate_price (low : 2^24 ≤ n)
    (hs : ∀ i ∈ pins, i ≤ n+2) (small : c.size ≤ n) :
    indicesSize (operands (relocated c pins).gates) ≤ 4*n := by
  have count := ReplayTable.operands c.gates
  unfold Cost.Code.size at small
  have pay := Packet.total_fee hs c.gates 0 (by omega)
  have early := Packet.early low
  rw [Nat.sub_zero] at pay
  simp only [Packet.fee,operands] at pay
  rw [indicesSize,operands,Lookup.operand_length,relocated_length]
  simp only [relocated,indicesSize,Lookup.operand_length] at small ⊢
  omega

public theorem relocated_indices_price (hs : ∀ i ∈ pins, i ≤ n+2) (small : c.size ≤ n)
    (idx : List Nat) :
    indicesSize (idx.map (atGate pins c.gates.length)) ≤
      Lookup.addressCost idx.length (n+n+2) := by
  have count := ReplayTable.operands c.gates
  unfold Cost.Code.size at small
  apply Lookup.cost_le
  · rw [List.length_map]
  intro i mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact Packet.relocated_address hs (by omega) j

public theorem relocated_count_price (hs : ∀ i ∈ pins, i ≤ n+2) (small : c.size ≤ n) :
    indicesSize (relocated c pins).count ≤ Lookup.addressCost c.count.length (n+n+2) :=
  relocated_indices_price hs small c.count

public theorem relocated_out_price (hs : ∀ i ∈ pins, i ≤ n+2) (small : c.size ≤ n) :
    indicesSize (relocated c pins).out ≤ Lookup.addressCost c.out.length (n+n+2) :=
  relocated_indices_price hs small c.out

public theorem relocated_price (low : 2^24 ≤ n)
    (hs : ∀ i ∈ pins, i ≤ n+2) (small : c.size ≤ n) :
    (relocated c pins).size ≤ 4*n + Lookup.addressCost c.count.length (n+n+2) +
      Lookup.addressCost c.out.length (n+n+2) :=
  Nat.add_le_add (Nat.add_le_add (relocated_gate_price low hs small)
    (relocated_count_price hs small)) (relocated_out_price hs small)

end TlsAuthentication.Foundations.Authority.Machine
