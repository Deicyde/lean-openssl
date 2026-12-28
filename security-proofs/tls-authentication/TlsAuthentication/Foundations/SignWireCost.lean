module

public import TlsAuthentication.Foundations.CaExactRegisters
import all TlsAuthentication.Foundations.CaExactRegisters
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.ReplayCount

/-!
# Cost of exposing registers from an actual network circuit

When replaying a fixed suffix after the public input, no operand ever
moves to a larger address. New output wires may name any intermediate
gate or input, including indices beyond the end of the source. Charge
their translated addresses in full, independently of the source packet.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Registers
open Targets Circuit Authority Authority.Lookup Authority.Exact Authority.Extract

private theorem backward (w : Nat) (answers : Bits) (j p : Nat)
    (mem : (historyPins w answers)[j]? = some p) : p ≤ j + 2 := by
  unfold historyPins at mem
  by_cases ok : j < w
  · rw [List.getElem?_append_left (by simpa only [List.length_map,List.length_range] using ok),
      List.getElem?_map,List.getElem?_range ok,Option.map_some] at mem
    exact Nat.le_of_eq (Option.some.inj mem).symm
  rw [List.getElem?_append_right (by rw [List.length_map,List.length_range]; omega)] at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? mem)
  split <;> omega

private theorem address_le (w : Nat) (answers : Bits) (n i : Nat) :
    atGate (historyPins w answers) n i ≤ i := by
  unfold atGate
  split
  · exact Nat.le_refl _
  cases eq : (historyPins w answers)[i - (n+2)]? with
  | none => simp only [Option.getD_none]; omega
  | some p =>
    have le := backward _ _ _ _ eq
    simp only [Option.getD_some]
    omega

@[expose] public def operands (c : Code) : List Nat := c.flatMap fun g => [g.1,g.2]

private theorem gate_charges (w : Nat) (answers : Bits) (n : Nat) (c : Code) :
    (operands (relocate (historyPins w answers) n c)).length = (operands c).length ∧
    ((operands (relocate (historyPins w answers) n c)).map (fun j => (natBits j).length)).sum ≤
      ((operands c).map (fun j => (natBits j).length)).sum := by
  induction c generalizing n with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons g rest ih =>
    obtain ⟨len,charged⟩ := ih (n+1)
    simp only [operands,relocate,List.flatMap_cons,List.cons_append,List.nil_append,
      List.length_cons,List.map_cons,List.sum_cons] at len charged ⊢
    exact ⟨by rw [len], Nat.add_le_add (Replay.bits_mono (address_le w answers n g.1))
      (Nat.add_le_add (Replay.bits_mono (address_le w answers n g.2)) charged)⟩

public theorem gate_cost (w : Nat) (answers : Bits) (r : Round) :
    indicesSize (operands (relocate (historyPins w answers) 0 r.code)) ≤ r.size := by
  obtain ⟨len,charged⟩ := gate_charges w answers 0 r.code
  have same : indicesSize (operands (relocate (historyPins w answers) 0 r.code)) ≤
      indicesSize (operands r.code) := by
    rw [indicesSize,indicesSize,len]
    exact Nat.add_le_add_left charged _
  unfold Round.size
  exact Nat.le_trans same (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans
    (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem grow (k : Nat) :
    (524288+(24+k)) * (2*(24+k)+11) + 3 ≤ 3 * 2^(24+k) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [← Nat.add_assoc 24 k 1,Nat.pow_succ,← Nat.mul_assoc 3]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 ih)
    let a := 524288+(24+k)
    let b := 2*(24+k)+11
    have h : b+2*a+2 ≤ a*b := by
      have le : 4*a ≤ a*b := by
        rw [Nat.mul_comm 4]
        apply Nat.mul_le_mul_left
        unfold b
        omega
      apply Nat.le_trans _ le
      unfold a b
      omega
    rw [show 524288+(24+k+1) = a+1 by unfold a; omega,
      show 2*(24+k+1)+11 = b+2 by unfold b; omega,Nat.succ_mul,Nat.mul_add]
    change a*b + a*2 + (b+2) + 3 ≤ (a*b+3)*2
    omega

private theorem output_room {n : Nat} (low : 2^24 ≤ n) :
    addressCost (524288+n.log2) (n+n+2) ≤ 3*n := by
  have nz : n ≠ 0 := by omega
  have lg := (Nat.le_log2 nz).mpr low
  have arith := grow (n.log2-24)
  rw [Nat.add_sub_of_le lg] at arith
  have high : (n+n+2).log2 < n.log2+1+1+1 := by
    apply (Nat.log2_lt (by omega : n+n+2 ≠ 0)).mpr
    have : n < 2^(n.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have cost : (natBits (n+n+2)).length ≤ 2*n.log2+9 := by
    simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      List.length_map,List.length_range]
    omega
  let m := 524288+n.log2
  have head : (natBits m).length ≤ 2*m+3 := by
    have := Nat.log2_le_self m
    simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      List.length_map,List.length_range]
    omega
  apply Nat.le_trans _ (Nat.le_trans arith (Nat.mul_le_mul_left 3 (Nat.log2_self_le nz)))
  change (natBits m).length + m * (natBits (n+n+2)).length ≤ m*(2*n.log2+11)+3
  have le := Nat.mul_le_mul_left m cost
  rw [show 2*n.log2+11 = (2*n.log2+9)+2 by omega,Nat.mul_add]
  omega

public theorem output_cost {n w : Nat} (low : 2^24 ≤ n) (width : w ≤ n) (answers : Bits)
    {r : Round} (price : r.size ≤ n) (is : List Nat) (len : is.length ≤ 524288+n.log2) :
    indicesSize (is.map (atGate (historyPins w answers) r.code.length)) ≤ 3*n := by
  have used : r.code.length ≤ n := by
    have op := ReplayTable.operands r.code
    unfold Round.size at price
    omega
  have fit : ∀ i ∈ is.map (atGate (historyPins w answers) r.code.length), i ≤ n+n+2 := by
    intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    unfold atGate
    split
    · omega
    cases eq : (historyPins w answers)[j - (r.code.length+2)]? with
    | none => simp only [Option.getD_none]; omega
    | some p =>
      have h := Exact.history_limit width answers p (List.mem_of_getElem? eq)
      simp only [Option.getD_some]
      omega
  exact Nat.le_trans (Lookup.cost_le _ _ _ (List.length_map _) fit)
    (Nat.le_trans (Lookup.addressCost_mono len (Nat.le_refl _)) (output_room low))

end TlsAuthentication.Foundations.Signatures.Order.Registers
