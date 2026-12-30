module

public import TlsAuthentication.Foundations.SignLinearActual

/-!
# One shared prefix, followed by arbitrary online slots

Each earlier passive command uses an idle query. Only the selected
instruction recomputes the passive prefix, once. The remaining slots
keep their chronological indices and the original output circuits.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Source

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {width i j : Nat} {r : Round} {l : Limits}

@[expose] public def padding : Oracle.Instruction :=
  ⟨⟨[],#v[1,1,1],[],[],[]⟩,Online.blank⟩

public theorem idle_tag (xs : Bits) : (Oracle.eval padding xs).tag = 7 := by rfl

@[expose] public def player (i : Nat) (op : Oracle.Instruction) (rs : Program)
    (f : Online.Schedule l q) : Oracle.Player :=
  ⟨List.replicate i padding ++ op :: Online.queries f.ask (i+1) (rs.drop (i+1)),
    ⟨f.left.result,f.right.result⟩⟩

public theorem depth (op : Oracle.Instruction) {rs : Program} (f : Online.Schedule l q)
    (pos : i < rs.length) : (player i op rs f).queries.length = rs.length := by
  simp only [player,List.length_append,List.length_replicate,List.length_cons,
    Online.query_length,List.length_drop]
  omega

private theorem padding_cost (n : Nat) :
    ((List.replicate n padding).map Oracle.Instruction.size).sum = 52*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,
      show padding.size = 52 by decide +kernel,Nat.mul_succ,Nat.add_comm]

/-- A sufficient syntax test, allowing any unused work in this program. -/
@[expose] public def Fits (q : Resources) (rs : Program) (i fee : Nat) : Prop :=
  let tail := rs.drop (i+1)
  416*i + 8*fee + 64*size tail + 3*(tail.length*q.endpoint) + 208*q.endpoint ≤ 8*q.work

public theorem tail_size (rs : Program) (n : Nat) : size (rs.drop n) ≤ size rs := by
  have eq := congrArg size (List.take_append_drop n rs)
  simp only [size,List.map_append,List.sum_append] at eq
  unfold size
  omega

/-- A simpler sufficient test for all network programs, including
programs using the entire original depth and gate allowance. -/
public theorem fits (cost : Adequate d plan en q) (a : d.Attacker)
    {fee : Nat} (pos : i < a.val.length) (low : fee ≤ 6*q.endpoint) :
    Fits q a.val i fee := by
  have room := cost.size.network
  have traffic := cost.traffic
  have small := Nat.le_trans (tail_size a.val (i+1)) a.property.2
  have depth := a.property.1
  have used := Nat.mul_le_mul_right q.endpoint
    (show i + (a.val.drop (i+1)).length ≤ d.limits.rounds by rw [List.length_drop]; omega)
  rw [Nat.add_mul] at used
  have slack := Nat.mul_le_mul_right q.endpoint cost.depth
  have available := cost.simulation
  rw [Nat.mul_succ,Nat.mul_comm q.endpoint d.limits.rounds] at available
  have pad := Nat.mul_le_mul_left i (show 416 ≤ 3*q.endpoint by omega)
  rw [Nat.mul_comm i 416,Nat.mul_left_comm i 3] at pad
  unfold Fits
  dsimp only
  omega

public theorem eligible (cost : Adequate d plan en q) (a : d.Attacker)
    {fee : Nat} (pos : i < a.val.length) (op : Oracle.Instruction) (paid : op.size ≤ fee)
    (budget : Fits q a.val i fee) (f : Online.Schedule d.limits q) :
    Oracle.Eligible (q.limits d.limits.rounds) (player i op a.val f) := by
  have room : d.limits.work ≤ q.endpoint := by have := cost.size.network; omega
  have low : 2^24 ≤ q.endpoint := Nat.le_trans cost.traffic room
  have right := f.right.charge low room
  have left := f.left.charge low room
  have small := Nat.le_trans (tail_size a.val (i+1)) (Nat.le_trans a.property.2 room)
  have tail := Online.query_bill f.ask low _ small (i+1)
  refine ⟨Nat.le_trans (Nat.le_of_eq (depth op f pos)) a.property.1,?_⟩
  change _ + (f.left.result.size + f.right.result.size) ≤ q.work
  simp only [player,List.map_append,List.sum_append,padding_cost,List.map_cons,List.sum_cons]
  dsimp only [Fits] at budget
  omega

public theorem replay (h : Family d plan q a z i r width)
    (env : Conditional.Environment d plan en q) (round : a.val[i]? = some r)
    (f : Online.Schedule d.limits q) (op : Oracle.Instruction)
    (ok : ∀ u : RowAt d plan q a z,
      Same (d.publicInput u.val.1) (Oracle.eval op (feed d plan a u.val.1 u.val.2 i))
        (atRound d plan a z u.val.1 u.val.2 i))
    (u : RowAt d plan q a z) (le : j ≤ i) (c : Oracle.Instruction)
    (present : (player i op a.val f).queries[j]? = some c) :
    Same (d.publicInput u.val.1) (Oracle.eval c (feed d plan a u.val.1 u.val.2 j))
      (atRound d plan a z u.val.1 u.val.2 j) := by
  simp only [player] at present
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · have inside := Nat.lt_trans lt (List.getElem?_eq_some_iff.mp round).choose
    rw [List.getElem?_append_left (by rw [List.length_replicate]; exact lt),
      List.getElem?_eq_getElem (by rw [List.length_replicate]; exact lt),
      List.getElem_replicate] at present
    cases present
    rw [h.quiet env lt (List.getElem?_eq_getElem inside) u]
    exact Same.idle (idle_tag _)
  rw [List.getElem?_append_right (by rw [List.length_replicate]; exact le),
    List.length_replicate,Nat.sub_self] at present
  cases present
  exact ok u

end TlsAuthentication.Foundations.Signatures.Order.Linear
