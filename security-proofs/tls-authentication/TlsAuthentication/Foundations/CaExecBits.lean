module

public import TlsAuthentication.Foundations.CaExecRun
public import TlsAuthentication.Foundations.CaExcess
public import TlsAuthentication.Foundations.SignBitsReduction
import all TlsAuthentication.Foundations.CaExactVisible
import all TlsAuthentication.Foundations.SignBitsInstruction
import all TlsAuthentication.Foundations.SignOnlineBill
import all TlsAuthentication.Foundations.PathIndex
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-! # Price of a single CA answer on the actual inputs

A byte can have a different decision tree for each bit. The initial
shared gates can implement any common preprocessing on the authority
input. No draw, reference trace, length or offset oracle is available.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)
variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}

open Spec.Tlsext Spec.Tlsext.Presentation BitsTest
variable {depth base i : Nat} {input : A → Bits} {out : A → Bytes}

public theorem candidate_fits {body : Bytes} (short : body.length ≤ 16384) :
    (candidateAt body i).length ≤ 16384 - (i+3) := by
  unfold candidateAt
  cases h : Codec.decode (α := Vec UInt8 0 (2^24-1)) (body.drop i) with
  | none => exact Nat.zero_le _
  | some pair =>
    obtain ⟨field,rest⟩ := pair
    have eq : Codec.encode field ++ rest = body.drop i :=
      (LawfulCodec.decode_eq_some_iff _ _ _).mp h
    have flat : field.items.flatMap Codec.encode = field.items := List.flatMap_singleton' _
    have enc : Codec.encode field = Exact.header field.items.length ++ field.items := by
      change field.encode = _
      simp only [Vec.encode,Vec.contents,flat]
      rfl
    have len := congrArg List.length eq
    rw [enc,List.length_append,List.length_append,Exact.header_length,List.length_drop] at len
    change field.items.length ≤ _
    omega

@[expose] public def Affordable (q : Resources) (width depth base : Nat) :=
  backCost width depth base ≤ q.endpoint*q.endpoint ∧
  bill q.endpoint (backCost width depth base) (tailCount width) +
    bill q.endpoint 0 3 ≤ q.work

public theorem affordable (cost : Adequate d plan en q) (le : width ≤ 16384) :
    Affordable q width 4 210000 := by
  have low : 2^24 ≤ q.endpoint := Nat.le_trans cost.traffic
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) cost.size.network))
  have room := Nat.mul_le_mul_right q.endpoint low
  have sim := Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth))
    cost.simulation
  have line := Online.growth 9990000 1 65 (by decide +kernel) low
  have bound : 2 * backCost width 4 210000 + tailCount width + 3 ≤ 9989999 := by
    unfold backCost tailCount
    rw [show gatesFor 4 = 36 by rfl]
    omega
  constructor
  · omega
  have prod := Nat.mul_le_mul_right (4*q.endpoint.log2+13) bound
  have more := Nat.mul_le_mul_right (4*q.endpoint.log2+13)
    (show 1 ≤ q.endpoint.log2 from (Nat.le_log2 (by omega : q.endpoint ≠ 0)).mpr (by omega))
  unfold Online.charge at line
  unfold bill
  rw [Nat.add_mul] at line
  rw [Nat.add_mul] at prod
  rw [Nat.mul_comm q.endpoint] at sim
  omega

public theorem at_calibration : Affordable Calibration.resources 16384 29 (2^44) := by
  unfold Affordable
  decide +kernel

public theorem build_answer (env : Conditional.Environment d plan en q)
    (paid : Affordable q width depth base) (max : width ≤ 65535)
    (small : ∀ u, (input u).length ≤ q.endpoint) (size : ∀ u, (out u).length ≤ width)
    (easy : Testable depth base input (bytes width out)) :
    ∃ c : Oracle.Instruction, c.size ≤ q.work ∧ ∀ u, (Oracle.eval c (input u)).left = out u := by
  have low : 2^24 ≤ q.endpoint := by
    have := env.cost.traffic
    have := env.cost.size.network
    omega
  obtain ⟨code,len,test⟩ := easy
  obtain ⟨front,n,seen⟩ := compute (input := input) code test
  let moves : A → Oracle.Move := fun u => ⟨0,0,[],out u⟩
  obtain ⟨r,eq,fields,correct⟩ := tail_round (m := moves) (w := width)
    (input := input) seen size max
  have fits : r.code.length ≤ backCost width depth base := by
    rw [eq]
    rw [bytes_length] at n
    exact Nat.le_trans n (Nat.add_le_add_right len _)
  let op := Oracle.Instruction.mk r Online.blank
  refine ⟨trimmed q.endpoint op,Nat.le_trans (Nat.add_le_add (trim_size low fits fields)
    (trim_size (r := Online.blank) low (Nat.le_refl 0) (Nat.le_refl 3))) paid.2,?_⟩
  intro u
  rw [trim_eval (Nat.le_trans (small u) (Nat.le_mul_of_pos_left _ (by omega)))
    (Nat.le_trans fits paid.1) (Nat.zero_le _)]
  exact correct u

end TlsAuthentication.Foundations.Authority.Machine
