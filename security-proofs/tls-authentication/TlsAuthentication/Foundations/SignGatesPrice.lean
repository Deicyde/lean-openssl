module

public import TlsAuthentication.Foundations.CaGateCalls
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.CaPacketDisplacement
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.SignWireCost
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.Resources

/-!
# Calibrated cost of repeated public component calls

At 64 rounds, three components per round give at most 192 calls
in a full replay. A call may take its inputs from the accumulated
registers. The estimate below pays the actual original operand fees
and the extra price of moving those addresses to the shared stack.
It does not assert that the remaining computations fit the extra fee.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority Authority.Machine Authority.Exact Registers
open Authority.Packet.Fragments (fee)
open Authority.Lookup (Code)

variable {first : Code} {steps : List Fragment} {c : Cost.Code} {pins : List Nat}

/-- Each component has its original size limit. Its input pins can reach
as far as 64 times that limit in the current register file. -/
@[expose] public def pricedFragment : Fragment → Prop
  | .gates _ => True
  | .call c pins => c.size ≤ 2^40 ∧ ∀ i ∈ pins, i ≤ 64 * 2^40

private theorem constants_price (le : first.length ≤ 64 * 2^40) :
    fee [(first.length,first.length),(0,0)] ≤ 196 := by
  have index : (natBits first.length).length ≤ 95 :=
    Nat.le_trans (Extract.Replay.bits_mono le) (by decide +kernel)
  change (natBits first.length).length + ((natBits first.length).length + (3 + (3 + 0))) ≤ 196
  omega

/-- The first 2^23 gates of a call can require long relocated addresses.
Later gate operands are already covered by the multiplicative term. -/
public theorem stack_calibrated (size : c.size ≤ 2^40)
    (le : first.length ≤ 64 * 2^40) (hs : ∀ i ∈ pins, i ≤ 64 * 2^40) :
    fee (stack first c pins).gates ≤
      fee first + 3 * fee c.gates + (2^23 * 202 + 196) := by
  have bound : ∀ i ∈ pins.map (·+2), i ≤ 64 * 2^40 + 2 := by
    intro i hi
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hi
    exact Nat.add_le_add_right (hs _ mem) _
  have count := gate_count_fee c.gates
  have paid := gate_fee_le c
  have pay := Packet.total_fee bound c.gates 0 (by omega)
  rw [Nat.sub_zero] at pay
  change fee (relocate (pins.map (· + 2)) 0 c.gates) ≤
    3 * fee c.gates + Packet.threshold (64 * 2^40) * (4*(64 * 2^40 : Nat).log2+18) at pay
  rw [show Packet.threshold (64 * 2^40) = 2^23 by decide +kernel,
    show (64 * 2^40 : Nat).log2 = 46 by decide +kernel] at pay
  have init := constants_price le
  simp only [stack,Packet.Fragments.fee_append,relocated]
  omega

/-- Keep the number of original gates separate from their relocated
address fees. The length bound controls the constants of the next call. -/
public theorem assembly_calibrated (ok : ∀ f ∈ steps, pricedFragment f)
    (bound : 6*first.length + extraCost steps + (2^40+12)*callCount steps ≤ 6*(64*2^40)) :
    let code := steps.foldl Fragment.attach first
    6*code.length ≤ 6*first.length + extraCost steps + (2^40+12)*callCount steps ∧
      fee code ≤ fee first + extraCost steps + (3*2^40 + (2^23*202+196))*callCount steps := by
  induction steps generalizing first with
  | nil =>
    simp only [List.foldl_nil,extraCost,callCount,List.map_nil,List.sum_nil]
    omega
  | cons f fs ih =>
    have here := ok f List.mem_cons_self
    have later := fun (first : Code) => ih (first := first) (fun g hg => ok g (List.mem_cons_of_mem _ hg))
    cases f with
    | gates program =>
      have count := gate_count_fee program
      simp only [extraCost,callCount,List.map_cons,List.sum_cons,Fragment.extra,Fragment.calls,
        Nat.zero_add,List.foldl_cons,Fragment.attach] at bound later ⊢
      have sub := later (first ++ program) (by rw [List.length_append]; omega)
      rw [List.length_append,Packet.Fragments.fee_append] at sub
      omega
    | call code wires =>
      obtain ⟨size,hs⟩ := here
      simp only [extraCost,callCount,List.map_cons,List.sum_cons,Fragment.extra,Fragment.calls,
        Nat.zero_add,List.foldl_cons,Fragment.attach] at bound later ⊢
      have count := gate_count_fee code.gates
      have small := Nat.le_trans (gate_fee_le code) size
      have price := stack_calibrated (first := first) size (by omega) hs
      have sub := later ((stack first code wires).gates) (by rw [stack_length]; omega)
      rw [stack_length] at sub
      omega

public theorem calls_bounds (ok : ∀ f ∈ steps, pricedFragment f)
    (calls : callCount steps ≤ 192) (extra : extraCost steps ≤ 100*2^40) :
    (assembleCalls steps).length ≤ 64*2^40 ∧ fee (assembleCalls steps) ≤ 677*2^40 := by
  have bounds := assembly_calibrated (first := []) ok (by simp only [List.length_nil]; omega)
  simp only [List.length_nil,show fee [] = 0 from rfl] at bounds
  unfold assembleCalls
  omega

public theorem calls_calibrated (ok : ∀ f ∈ steps, pricedFragment f)
    (calls : callCount steps ≤ 192) (extra : extraCost steps ≤ 100*2^40) :
    fee (assembleCalls steps) ≤ 677*2^40 :=
  (calls_bounds ok calls extra).2

end TlsAuthentication.Foundations.Signatures.Order.Observed
