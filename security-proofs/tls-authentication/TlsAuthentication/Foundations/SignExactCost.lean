module

public import TlsAuthentication.Foundations.SignExactFeeds
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.LookupProject

/-!
# Work obstruction on the actual signature cells

The upper estimate for a nonconstant round cannot fit if the cell uses
more public inputs than the work limit. Even charging actual instructions
instead of estimates does not rescue a projected table with one row per
distinct required feed. A different circuit need not keep such a table.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Synthesis
open Targets Targets.Recorder Composition Experiment Circuit Authority
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d} {i : Nat} {ε : Rat}

@[expose] public def ConstantAt (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) : Prop :=
  ∃ m, Fixed (keys d plan q a z i) (fun b => policy d plan a z i (wire b)) m

private theorem term_le (f : Nat → Nat) (is : List Nat) (hi : i ∈ is) :
    f i ≤ (is.map f).sum := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | tail
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

public theorem varying_cost (reg : Registered d en) (range : i ≤ a.val.length)
    (varies : ¬ ConstantAt d plan q a z i) :
    (Signatures.rows d plan (instrument actual) q a z).length ≤ work d plan q a z := by
  have charged : roundWork d plan q a z i ≤ work d plan q a z :=
    term_le _ _ (List.mem_range.mpr (Nat.lt_succ_of_le range))
  unfold roundWork cost at charged
  unfold ConstantAt at varies
  rw [dite_eq_right varies] at charged
  exact Nat.le_trans (rows_le_keys reg plan q a z i)
    (Nat.le_trans (rows_le_tableCost _ _) charged)

public theorem large_cell (high : (q.work : Rat) * keyMassLimit ≤ ε)
    (mass : ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit) :
    q.work < (Signatures.rows d plan (instrument actual) q a z).length := by
  apply Nat.lt_of_not_ge
  intro le
  exact Rat.not_lt.mpr (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr le) (by decide +kernel : 0 ≤ keyMassLimit)) high) mass

public theorem varying_over_budget (reg : Registered d en)
    (high : (q.work : Rat) * keyMassLimit ≤ ε)
    (mass : ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit)
    (range : i ≤ a.val.length) (varies : ¬ ConstantAt d plan q a z i) :
    q.work < work d plan q a z :=
  Nat.lt_of_lt_of_le (large_cell high mass) (varying_cost reg range varies)

public theorem calibrated_over_budget
    (env : Conditional.Environment d plan en Calibration.resources)
    (mass : Calibration.errors.signature <
      ((Signatures.rows d plan (instrument actual) Calibration.resources a z).length : Rat) *
        keyMassLimit)
    (range : i ≤ a.val.length) (varies : ¬ ConstantAt d plan Calibration.resources a z i) :
    Calibration.resources.work < work d plan Calibration.resources a z :=
  varying_over_budget env.registry (by decide +kernel) mass range varies

/-- The cost here is the actual description size from the original
oracle game. The row test can project to any chosen input wires. -/
public theorem projected_over_budget (reg : Registered d en)
    (high : (q.work : Rat) * keyMassLimit ≤ ε)
    (mass : ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit)
    {xs : List Bits} (reprs : Represents d plan q a z i xs)
    (indices : List Nat) (out k : Nat) (row : Bits → Lookup.Row) :
    q.work < (Oracle.Packed.round k (Lookup.project indices out (xs.map row))).size := by
  have bound := projected_size indices out (xs.map row) k
  rw [List.length_map] at bound
  exact Nat.lt_of_lt_of_le (large_cell high mass)
    (Nat.le_trans (rows_le_representatives reg reprs) bound)

/-- If a player materializes this projected table in either half of a
query or its final instruction, it cannot be charged to the original game. -/
public theorem ineligible (reg : Registered d en)
    (high : (q.work : Rat) * keyMassLimit ≤ ε)
    (mass : ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit)
    {xs : List Bits} (reprs : Represents d plan q a z i xs)
    {indices : List Nat} {out k : Nat} {row : Bits → Lookup.Row}
    {p : Oracle.Player} {op : Oracle.Instruction} (mem : op ∈ p.queries ++ [p.final])
    (uses : let r := Oracle.Packed.round k (Lookup.project indices out (xs.map row))
            op.first = r ∨ op.second = r) :
    ¬ Oracle.Eligible (q.limits d.limits.rounds) p := by
  have large := projected_over_budget reg high mass reprs indices out k row
  have costly : q.work < op.size := by
    unfold Oracle.Instruction.size
    rcases uses with first | second
    · rw [first]; exact Nat.lt_of_lt_of_le large (Nat.le_add_right _ _)
    · rw [second]; exact Nat.lt_of_lt_of_le large (Nat.le_add_left _ _)
  have sum : op.size ≤ ((p.queries ++ [p.final]).map Oracle.Instruction.size).sum := by
    generalize p.queries ++ [p.final] = all at mem ⊢
    induction all with
    | nil => contradiction
    | cons c cs ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | later
      · exact Nat.le_add_right _ _
      exact Nat.le_trans (ih later) (Nat.le_add_left _ _)
  rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at sum
  exact fun ok => Nat.not_le.mpr costly (Nat.le_trans sum ok.2)

end TlsAuthentication.Foundations.Signatures.Order.Synthesis
