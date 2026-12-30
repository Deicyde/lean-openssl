module

public import TlsAuthentication.Foundations.SignGatesCountPath
public import TlsAuthentication.Foundations.SignGatesRun
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.SignGatesRun
import all TlsAuthentication.Composition

/-!
# Service component invocations across the signing simulation

A query at index n can reach its own server call after at most n earlier
calls. Both halves of the terminal answer can replay the entire script.
The bound counts component invocations only. It does not price the gates
or the other computations needed by these traces.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Service Spec.TlsConn Authority.Machine

variable {codes : Components} {slots n : Nat} {program : Program} {tape : Bytes}
  {p : PublicInput} {bits : Bits} {log : List (Call × Result)}

@[expose] public def componentTrace (codes : Components) (slots : Nat) (program : Program)
    (tape : Bytes) (p : PublicInput) (n : Nat) (bits : Bits) (log : List (Call × Result)) :=
  questionTrace codes slots p tape (Circuit.run p program (initialBits p))
    (fun _ => {}) n (bits.drop (initialBits p).length) log

public theorem component_calls_le :
    (componentTrace codes slots program tape p n bits log).2.length ≤
      3 * min (n+1) program.length :=
  question_calls (run_within p program _ (Nat.le_refl _))

public theorem component_trace {addr : Vector UInt8 4} {l : Limits} {grid : Grid l}
    {v : ResultView}
    (done : runComponents addr l codes slots program tape grid p n bits = .done v) :
    let tr := componentTrace codes slots program tape p n bits v.log
    tr.1 = v.world ∧ tr.2.length ≤ 3 * min (n+1) program.length := by
  unfold runComponents at done
  exact ⟨question_trace (execute_iff.mp done).1,component_calls_le⟩

public theorem component_calls_calibrated (eligible : Circuit.Eligible Calibration.network program) :
    (componentTrace codes slots program tape p n bits log).2.length ≤ 192 := by
  have size : program.length ≤ 64 := eligible.1
  exact Nat.le_trans component_calls_le (by omega)

/-- One replay per question, followed by two copies of the terminal replay. -/
@[expose] public def totalCalls (codes : Components) (slots : Nat) (program : Program)
    (tape : Bytes) (p : PublicInput) (answers : Nat → Bits)
    (logs : Nat → List (Call × Result)) : Nat :=
  let cost := fun n => (componentTrace codes slots program tape p n (answers n) (logs n)).2.length
  ((List.range program.length).map cost).sum + 2 * cost program.length

private theorem prefixes (cost : Nat → Nat) (pay : ∀ n, cost n ≤ 3 * (n+1)) (k : Nat) :
    ((List.range k).map cost).sum ≤ 3 * (k*(k+1)/2) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have next := pay k
    have eq : (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) := by
      rw [Nat.mul_comm (k+1),Nat.add_assoc, Nat.add_mul]
    rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,eq]
    omega

public theorem total_calls_le (codes : Components) (slots : Nat) (program : Program)
    (tape : Bytes) (p : PublicInput) (answers : Nat → Bits)
    (logs : Nat → List (Call × Result)) :
    totalCalls codes slots program tape p answers logs ≤
      3 * (program.length * (program.length+1) / 2 + 2 * program.length) := by
  unfold totalCalls
  rw [Nat.mul_add,Nat.mul_left_comm 3 2]
  refine Nat.add_le_add (prefixes _ (fun n => Nat.le_trans component_calls_le ?_) _)
    (Nat.mul_le_mul_left 2 (Nat.le_trans component_calls_le ?_))
  · exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  · exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

public theorem calibrated_calls (eligible : Circuit.Eligible Calibration.network program)
    (codes : Components) (slots : Nat) (tape : Bytes) (p : PublicInput)
    (answers : Nat → Bits) (logs : Nat → List (Call × Result)) :
    totalCalls codes slots program tape p answers logs ≤ 6624 := by
  have size : program.length ≤ 64 := eligible.1
  have area : program.length * (program.length+1) ≤ 64*65 :=
    Nat.mul_le_mul size (Nat.succ_le_succ size)
  exact Nat.le_trans (total_calls_le _ _ _ _ _ _ _) (by omega)

end TlsAuthentication.Foundations.Signatures.Order.Observed
