module

public import TlsAuthentication.Foundations.DrawScript

/-!
# Necessary work for a literal sequence of generator requests

The lower bound is for all adaptive programs producing the given moves.
The numerical example at the end is a family of lists of requests. No
claim is made that a reference handshake executes those lists.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Circuit

private theorem base (n : Nat) : 3 ≤ (natBits n).length := by
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,List.length_map,List.length_range]
  omega

private theorem cost (xs : List Nat) : 3 + 3 * xs.length ≤ indicesSize xs := by
  refine Nat.add_le_add (base xs.length) ?_
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := base x
    rw [List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem wires (xs : List (Vector Nat 8)) :
    (xs.flatMap Vector.toList).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,Vector.length_toList,ih,List.length_cons]
    omega

private theorem half (r : Circuit.Round) : 24 + 24 * r.packet.length ≤ r.size := by
  have gates := cost (r.code.flatMap fun pair => [pair.1,pair.2])
  have tag := cost r.tag.toList
  rw [Vector.length_toList] at tag
  have arg := cost r.argument
  have len := cost r.count
  have body := cost (r.packet.flatMap Vector.toList)
  rw [wires] at body
  unfold Circuit.Round.size
  omega

public theorem instruction_floor (u : Oracle.Instruction) (past : Bits) :
    48 + 24 * (Oracle.eval u past).left.length ≤ u.size := by
  have one := half u.first
  have two := half u.second
  simp only [Oracle.Instruction.size,Oracle.eval,Oracle.payload,List.length_map,List.length_take]
  omega

public theorem Emits.work {replace : Bool} {tape : Bytes} {past final : Bits}
    {us : List Oracle.Instruction} {rs : List Receipt}
    (h : Emits replace tape past us rs final) :
    48 * rs.length + 24 * volume rs ≤ (us.map Oracle.Instruction.size).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons _ past _ u later x xs request _ ih =>
    have one := instruction_floor u past
    rw [request,show x.move.left.length = x.count by simp [Receipt.move]] at one
    rw [List.length_cons,List.map_cons,List.sum_cons,
      show volume (x :: xs) = x.count + volume xs from rfl]
    omega

public theorem Emits.necessary {q : Resources} {p : Oracle.Player}
    {replace : Bool} {tape : Bytes} {past final : Bits} {rs : List Receipt}
    (h : Emits replace tape past p.queries rs final) (allowed : Oracle.Eligible q.generator p) :
    48 * (rs.length + 1) + 24 * volume rs ≤ q.work := by
  have size : (p.queries.map Oracle.Instruction.size).sum + p.final.size ≤ q.work := allowed.2
  have paid := h.work
  have last := instruction_floor p.final final
  omega

private theorem ones (n : Nat) (r : Receipt) (one : r.count = 1) :
    volume (List.replicate n r) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,show volume (r :: List.replicate n r) =
      r.count + volume (List.replicate n r) from rfl,one,ih,Nat.add_comm]

/-- All deployment, algorithm, share, and work parameters remain fixed.
Changing only the tape length to the largest allowed by drawWork gives
a metered sequence which every direct replay exceeds the budget to emit. -/
public theorem draw_allowance {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
    {en : Enrollment Ω} {q : Resources} (env : Conditional.Environment d plan en q) :
    let q' := {q with draws := q.work / 24}
    Conditional.Environment d plan en q' ∧
      ∃ rs : List Receipt, (∀ x ∈ rs, x.part = 1 ∧ x.count = 1 ∧ x.answer.length = 1) ∧
      116 + (rs.length + volume rs) ≤ q'.draws ∧
      ∀ p, Oracle.Eligible q'.generator p → ∀ replace tape past final,
        ¬ Emits replace tape past p.queries rs final := by
  dsimp only
  have lower := env.cost.draws
  have room := env.cost.drawWork
  constructor
  · exact {env with cost := ⟨env.cost.size,env.cost.exchange,env.cost.traffic,env.cost.depth,
      env.cost.simulation,by dsimp only; omega,by dsimp only; omega,env.cost.shares⟩}
  let x : Receipt := ⟨1,.publicDrbg,1,[0]⟩
  let n := (q.work / 24 - 116) / 2
  have sum := ones n x rfl
  refine ⟨List.replicate n x,?_,?_,?_⟩
  · intro y mem
    obtain rfl := (List.mem_replicate.mp mem).2
    exact ⟨rfl,rfl,rfl⟩
  · rw [List.length_replicate,sum]; unfold n; omega
  · intro p allowed replace tape past final h
    have must := h.necessary (q := {q with draws := q.work / 24}) allowed
    rw [List.length_replicate,sum] at must
    change 48 * (n + 1) + 24 * n ≤ q.work at must
    unfold n at must
    omega

end TlsAuthentication.Foundations.Generator
