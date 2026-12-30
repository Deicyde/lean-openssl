module

public import TlsAuthentication.Foundations.CaGateCalls
public import TlsAuthentication.Foundations.CaGatePrice
public import TlsAuthentication.Foundations.CaGateTail
import all TlsAuthentication.Foundations.SignBitsInstruction
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # A CA answer priced from actual operand lengths

Up to 53 endpoint descriptions may be spent on the common prefix.
The remaining budget pays for a depth-two decision per output bit,
the count, every output wire and the unused half of the instruction.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open BitsTest
open Cut (binAt)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {codes : Components}
  {r : Recorder} {i depth base count : Nat} {e : Advantages}
  {L : Layout d plan q a z} {P : Ω → Prop}
open Packet.Fragments (fee)
open Lookup (Code)
variable {n width : Nat} {A : Type} {input : A → Bits} {ans : A → Bytes}
  {first : Code}

private theorem tail_price (low : 2^24 ≤ n) (short : width ≤ 16384) :
    bill n (gatesFor 2 * (16 + 8 * width)) (tailCount width) +
      (4*n.log2+8) + bill n 0 3 ≤ 12*n := by
  have bound : 2*(6*(16 + 8 * width)) + tailCount width + 3 + 2 ≤ 1704200 := by
    unfold tailCount
    omega
  have count := Nat.mul_le_mul_right (4*n.log2+13) bound
  have line := Online.growth 1704200 1 12 (by decide +kernel) low
  have high := (Nat.le_log2 (by omega : n ≠ 0)).mpr low
  change 1 * ((1704200+n.log2)*(4*n.log2+13)+12) ≤ _ at line
  rw [Nat.add_mul] at line
  rw [show gatesFor 2 = 6 from rfl]
  unfold bill
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.zero_mul] at count ⊢
  omega

public theorem measured_answer (env : Conditional.Environment d plan en q)
    (short : width ≤ 16384) (small : ∀ u, (input u).length ≤ q.endpoint)
    (size : ∀ u, (ans u).length ≤ width) (paid : fee first ≤ 53*q.endpoint)
    (read : Simple (fun u => gates (input u) first) (bytes width ans) 2) :
    ∃ op : Oracle.Instruction, op.size ≤ q.work ∧
      ∀ u, (Oracle.eval op (input u)).left = ans u := by
  have low : 2^24 ≤ q.endpoint := by
    have := env.cost.traffic
    have := env.cost.size.network
    omega
  obtain ⟨rest,r,eq,tail,fields,correct⟩ :=
    answer_suffix first (Nat.le_trans short (by decide)) size read
  have fits : r.code.length ≤ q.endpoint*q.endpoint := by
    have count := gate_count_fee first
    have room := Nat.mul_le_mul_right q.endpoint low
    rw [eq,List.length_append]
    rw [show gatesFor 2 = 6 from rfl] at tail
    omega
  let op := Oracle.Instruction.mk r Online.blank
  refine ⟨trimmed q.endpoint op,?_,?_⟩
  · have fst := trim_prefix low eq tail fields fits
    have snd := trim_size (r := Online.blank) low (Nat.le_refl 0) (Nat.le_refl 3)
    have bound := tail_price low short
    have sim := Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ env.cost.depth))
      env.cost.simulation
    rw [Nat.mul_comm q.endpoint] at sim
    apply Nat.le_trans (Nat.add_le_add fst snd)
    omega
  intro u
  rw [trim_eval (Nat.le_trans (small u) (Nat.le_mul_of_pos_left _ (by omega))) fits (Nat.zero_le _)]
  exact correct u

end TlsAuthentication.Foundations.Authority.Machine
