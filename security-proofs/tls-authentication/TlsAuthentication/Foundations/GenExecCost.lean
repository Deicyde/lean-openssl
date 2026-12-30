module

public import TlsAuthentication.Foundations.SignBitsProgram
public import TlsAuthentication.Foundations.SignOnlineBill
public import TlsAuthentication.Foundations.OfferPrice
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.SignOnlineBill

/-!
# One generator decision after a shared computation

The readout uses one bit, so the adaptive probe tree is paid for once.
The price includes every wire address, the second instruction half and
the existing allowance for all the offer's generator requests.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Signatures.Order Signatures.Order.BitsTest

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {depth base : Nat}

@[expose] public def Affordable (q : Resources) (depth base : Nat) : Prop :=
  base + gatesFor depth ≤ q.endpoint*q.endpoint ∧
    bill q.endpoint (base + gatesFor depth) 3 + bill q.endpoint 0 3 + 494181 ≤ q.work

private theorem nondecreasing {i j : Nat} (h : i ≤ j) : gatesFor i ≤ gatesFor j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    apply Nat.le_trans ih
    cases k with
    | zero => decide
    | succ k => change gatesFor (k+1) ≤ 2*gatesFor (k+1)+4; omega

public theorem affordable_of_le {depth' base' : Nat} (paid : Affordable q depth base)
    (branch : depth' ≤ depth) (common : base' ≤ base) : Affordable q depth' base' := by
  have total := Nat.add_le_add common (nondecreasing branch)
  refine ⟨Nat.le_trans total paid.1,Nat.le_trans ?_ paid.2⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ total) _)) _) _) _

private theorem reserve (a b f : Nat) (h : 494211 ≤ f) :
    a + 15 + (b + 15) + 494181 ≤ a + b + f + 12 := by omega

public theorem affordable_total (cost : Adequate d plan en q)
    (small : base + gatesFor depth ≤ 4990000) : Affordable q depth base := by
  have low : 2^24 ≤ q.endpoint := by
    have := cost.traffic
    have := cost.size.network
    omega
  have room := Nat.mul_le_mul_right q.endpoint low
  have sim := Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth))
    cost.simulation
  rw [Nat.mul_comm q.endpoint] at sim
  refine ⟨by omega,?_⟩
  have line := Online.growth 9990000 1 65 (by decide +kernel) low
  have log : 24 ≤ q.endpoint.log2 := (Nat.le_log2 (by omega : q.endpoint ≠ 0)).mpr low
  have count : 2*(base + gatesFor depth)+3+3+9994 ≤ 9990000+q.endpoint.log2 := by omega
  have charged := Nat.mul_le_mul_right (4*q.endpoint.log2+13) count
  rw [Nat.add_mul _ 9994,Nat.add_mul _ 3] at charged
  unfold Online.charge at line
  rw [Nat.one_mul] at line
  apply Nat.le_trans _ (Nat.le_trans line sim)
  apply Nat.le_trans _ (Nat.add_le_add_right charged 12)
  unfold bill
  have enough : 109 ≤ 4*q.endpoint.log2+13 := by omega
  have reserved := Nat.mul_le_mul_left 9994 enough
  exact reserve _ _ _ (Nat.le_trans (by decide +kernel : 494211 ≤ 9994 * 109) reserved)

public theorem affordable (cost : Adequate d plan en q) : Affordable q 0 4900000 :=
  affordable_total cost (by decide +kernel)

public theorem adaptive (cost : Adequate d plan en q) : Affordable q 15 4900000 :=
  affordable_total cost (by decide +kernel)

public theorem at_calibration : Affordable Calibration.resources 44 (2^47) := by
  unfold Affordable
  decide +kernel

private theorem low_bit (xs : Bits) (j : Nat) :
    readNat xs [j,j,j] % 2 = 1 ↔ wire xs j = true := by
  simp only [readNat,List.foldr_cons,List.foldr_nil]
  cases wire xs j <;> decide

public theorem compile_test {A : Type} {data : A → Bits} {keep : A → Bool}
    (cost : Adequate d plan en q)
    (len : ∀ u, (data u).length ≤ q.endpoint*q.endpoint)
    (paid : Affordable q depth base)
    (easy : Testable depth base data [⟨fun _ => True,keep⟩]) :
    ∃ op : Oracle.Instruction, op.size + 494181 ≤ q.work ∧
      ∀ u, Oracle.guess (Oracle.eval op (data u)) ↔ keep u = true := by
  have low : 2^24 ≤ q.endpoint := by
    have := cost.traffic
    have := cost.size.network
    omega
  obtain ⟨common,size,read⟩ := easy
  obtain ⟨code,bound,bits⟩ := BitsTest.compute (input := data) common read
  obtain ⟨i,correct⟩ := bits _ List.mem_cons_self
  rw [List.length_singleton,Nat.mul_one] at bound
  have fits := Nat.le_trans bound (Nat.add_le_add_right size _)
  let front : Round := ⟨code,#v[i,i,i],[],[],[]⟩
  let op : Oracle.Instruction := ⟨front,Online.blank⟩
  have left := trim_size (r := front) low fits (Nat.le_refl 3)
  have right := trim_size (r := Online.blank) low (Nat.le_refl 0) (Nat.le_refl 3)
  refine ⟨trimmed q.endpoint op,Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add left right) 494181) paid.2,?_⟩
  intro u
  rw [trim_eval (len u) (Nat.le_trans fits paid.1) (Nat.zero_le _)]
  change readNat (gates (data u) code) [i,i,i] % 2 = 1 ↔ _
  rw [low_bit,correct u trivial]

/-- A single probe can read a shared output gate. A depth-zero
decision must already be constant on the whole family. -/
public theorem from_wire {A : Type} {data : A → Bits} {keep : A → Bool}
    (code : Authority.Lookup.Code) (size : code.length ≤ base) (i : Nat)
    (bit : ∀ u, wire (gates (data u) code) i = keep u) :
    Testable 1 base data [⟨fun _ => True,keep⟩] := by
  refine ⟨code,size,?_⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  refine ⟨i,?_⟩
  intro b u v hu hv
  exact (bit u).symm.trans (hu.2.trans (hv.2.symm.trans (bit v)))

public theorem compile_wire {A : Type} {data : A → Bits} {keep : A → Bool}
    (cost : Adequate d plan en q)
    (len : ∀ u, (data u).length ≤ q.endpoint*q.endpoint)
    (code : Authority.Lookup.Code) (size : code.length ≤ 4900000) (i : Nat)
    (bit : ∀ u, wire (gates (data u) code) i = keep u) :
    ∃ op : Oracle.Instruction, op.size + 494181 ≤ q.work ∧
      ∀ u, Oracle.guess (Oracle.eval op (data u)) ↔ keep u = true :=
  compile_test cost len (affordable_of_le (adaptive cost) (by decide : 1 ≤ 15)
    (Nat.le_refl _)) (from_wire code size i bit)

end TlsAuthentication.Foundations.Generator.Machine
