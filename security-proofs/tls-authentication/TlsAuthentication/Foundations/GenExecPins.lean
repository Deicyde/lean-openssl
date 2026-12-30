module

public import TlsAuthentication.Foundations.GenExecRows

/-!
# Testing a disjunction of partial input assignments

Each pair selects a raw wire and a polarity. Conjoin the literals of
each clause and accept if any clause matches. The circuit has three
NANDs per literal and four per clause. The initial false constant is the
accumulator, so the empty disjunction uses no gates. An empty clause
tests true. Out-of-range addresses retain the game's zero extension.
-/

namespace TlsAuthentication.Foundations.Generator.Machine.Pins
open Targets Signatures.Order.BitsTest
open Circuit (Bits wire gates)
open Authority.Lookup (Code run run_append wire_after literal merge stride)

public abbrev Clause := List (Nat × Bool)
public abbrev DNF := List Clause

@[expose] public def cost (ds : DNF) : Nat := ds.length + (ds.map List.length).sum

@[expose] public def matchesAll (c : Clause) (data : Bits) : Prop :=
  ∀ p ∈ c, wire data p.1 = p.2

@[expose] public def accepts (ds : DNF) (data : Bits) : Prop :=
  ∃ c ∈ ds, matchesAll c data

/-- The base is the current address of the original false constant.
Each appended NAND shifts it by one. -/
@[expose] public def literals : Nat → Clause → Code
  | _, [] => []
  | start, (i,b) :: cs =>
    literal b (start + (2+i)) ++ literals (3+start) cs

@[expose] public def clause (start : Nat) (c : Clause) : Code :=
  (start,start) :: literals (1+start) c

@[expose] public def step (start : Nat) (c : Clause) : Code :=
  clause start c ++ merge true (stride c.length)

@[expose] public def program : Nat → DNF → Code
  | _, [] => []
  | start, c :: ds => step start c ++ program (stride c.length + 3 + start) ds

private theorem literal_count (start : Nat) (c : Clause) :
    (literals start c).length = 3*c.length := by
  induction c generalizing start with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨i,b⟩ := p
    rw [literals,List.length_append,ih,List.length_cons,Nat.mul_succ,
      show (literal b (start + (2+i))).length = 3 from rfl,Nat.add_comm]

public theorem clause_count (start : Nat) (c : Clause) :
    (clause start c).length = stride c.length := by
  rw [clause,List.length_cons,literal_count]
  rfl

public theorem step_count (start : Nat) (c : Clause) :
    (step start c).length = stride c.length + 3 := by
  rw [step,List.length_append,clause_count]
  rfl

public theorem count (start : Nat) (ds : DNF) :
    (program start ds).length = 3*(ds.map List.length).sum + 4*ds.length := by
  induction ds generalizing start with
  | nil => rfl
  | cons c ds ih =>
    rw [program,List.length_append,step_count,ih,List.map_cons,List.sum_cons,List.length_cons]
    unfold stride
    omega

variable {start : Nat} {data xs : Bits}

private def Aligned (data xs : Bits) (start : Nat) : Prop :=
  ∀ i, wire xs (start+i) = wire (false :: true :: data) i

private theorem Aligned.shift (h : Aligned data xs start) (code : Code) :
    Aligned data (run xs code) (code.length+start) := by
  intro i
  rw [Nat.add_assoc,wire_after,h]

private theorem literal_read (b : Bool) (i : Nat) (xs : Bits) :
    wire (run xs (literal b i)) 0 = true ↔ wire xs 0 = true ∧ wire xs i = b := by
  have here (x : Bool) (ys : Bits) : wire (x :: ys) 0 = x := rfl
  have later (x : Bool) (ys : Bits) (j : Nat) : wire (x :: ys) (j+1) = wire ys j := rfl
  cases b <;>
    simp only [literal,run,List.foldl_cons,List.foldl_nil,here,later,Bool.false_eq_true,
      ↓reduceIte] <;> cases wire xs i <;> cases wire xs 0 <;> decide

private theorem merge_read (i : Nat) (xs : Bits) :
    wire (run xs (merge true i)) 0 = true ↔ wire xs i = true ∨ wire xs 0 = true := by
  change (!((!(wire xs i && wire xs i)) && (!(wire xs 0 && wire xs 0)))) = true ↔ _
  cases wire xs i <;> cases wire xs 0 <;> decide

private theorem read_literals (align : Aligned data xs start) (c : Clause) :
    wire (run xs (literals start c)) 0 = true ↔ wire xs 0 = true ∧ matchesAll c data := by
  induction c generalizing start xs with
  | nil => simp [literals,run,matchesAll]
  | cons p c ih =>
    obtain ⟨i,b⟩ := p
    let part := literal b (start + (2+i))
    have pos : wire xs (start + (2+i)) = wire data i := by
      rw [align,Nat.add_comm 2 i]
      rfl
    have next : Aligned data (run xs part) (3+start) := align.shift part
    rw [literals,run_append,ih next,literal_read,pos]
    simp [matchesAll,and_assoc]

private theorem read_clause (align : Aligned data xs start) (c : Clause) :
    wire (run xs (clause start c)) 0 = true ↔ matchesAll c data := by
  let init : Code := [(start,start)]
  have origin : wire xs start = false := align 0
  have yes : wire (run xs init) 0 = true := by
    change (!(wire xs start && wire xs start)) = true
    rw [origin]; rfl
  change wire (run xs (init ++ literals (1+start) c)) 0 = true ↔ _
  have next : Aligned data (run xs init) (1+start) := align.shift init
  rw [run_append,read_literals next,yes,eq_self,true_and]

private theorem read_step (align : Aligned data xs start) (c : Clause) :
    wire (run xs (step start c)) 0 = true ↔ wire xs 0 = true ∨ matchesAll c data := by
  rw [step,run_append,merge_read,read_clause align,← clause_count start c,
    ← Nat.add_zero (clause start c).length,wire_after]

private theorem read_program (align : Aligned data xs start) (ds : DNF) :
    wire (run xs (program start ds)) 0 = true ↔ wire xs 0 = true ∨ accepts ds data := by
  induction ds generalizing start xs with
  | nil => simp [program,run,accepts]
  | cons c ds ih =>
    have next := align.shift (step start c)
    rw [step_count] at next
    rw [program,run_append,ih next,read_step align]
    simp [accepts,or_assoc]

public theorem correct (ds : DNF) (data : Bits) :
    wire (gates data (program 0 ds)) 0 = true ↔ accepts ds data := by
  have init : Aligned data (false :: true :: data) 0 := by intro i; rw [Nat.zero_add]
  exact (read_program init ds).trans (or_iff_right (by decide : ¬false = true))

public theorem size (ds : DNF) : (program 0 ds).length ≤ 4*cost ds := by
  rw [count,cost]
  omega

private theorem more {A : Type} {data : A → Bits} {cols : List (Bit A)} {depth base : Nat}
    (positive : 0 < depth) (one : Testable 1 base data cols) :
    Testable depth base data cols := by
  obtain ⟨code,small,ok⟩ := one
  refine ⟨code,small,?_⟩
  intro f mem
  obtain ⟨i,decided⟩ := ok f mem
  cases depth with
  | zero => omega
  | succ n => exact ⟨i,fun b => fixed_bit (decided b)⟩

/-- The compiled program computes the label on an arbitrary family of
raw input tapes. No common input width or ceiling on pin numbers is needed. -/
public theorem testable_of_le {A : Type} {data : A → Bits} {keep : A → Bool}
    {depth base : Nat} (ds : DNF) (positive : 0 < depth) (small : 4*cost ds ≤ base)
    (separates : ∀ u, accepts ds (data u) ↔ keep u = true) :
    Testable depth base data [⟨fun _ => True,keep⟩] := by
  apply more positive
  refine from_wire (program 0 ds) (Nat.le_trans (size ds) small) 0 ?_
  intro u
  simpa using (correct ds (data u)).trans (separates u)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {P : Ω → Prop}

public theorem testable (ds : DNF) (small : cost ds ≤ 1000000)
    (separates : ∀ r : Row d plan en q a P, accepts ds r.val.1 ↔ r.val.2 = true) :
    Testable 15 4900000 (fun r : Row d plan en q a P => r.val.1)
      [⟨fun _ => True,fun r => r.val.2⟩] :=
  testable_of_le ds (by decide) (by omega) separates

public theorem of_separation (ds : DNF) (small : cost ds ≤ 1000000)
    (positive : ∀ r : Row d plan en q a P, r.val.2 = true → accepts ds r.val.1)
    (negative : ∀ r : Row d plan en q a P, r.val.2 = false → ¬ accepts ds r.val.1) :
    Testable 15 4900000 (fun r : Row d plan en q a P => r.val.1)
      [⟨fun _ => True,fun r => r.val.2⟩] := by
  apply testable ds small
  intro r
  refine ⟨?_,positive r⟩
  intro ok
  cases bit : r.val.2 with
  | false => exact (negative r bit ok).elim
  | true => rfl

end TlsAuthentication.Foundations.Generator.Machine.Pins
