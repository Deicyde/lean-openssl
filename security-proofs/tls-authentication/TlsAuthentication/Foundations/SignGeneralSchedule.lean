module

public import TlsAuthentication.Foundations.SignGeneralAdvice
import all TlsAuthentication.Foundations.SignOrderAdaptive

/-!
# In-order coupling of the actual service and signature challenger

For each fixed independent advice and enrollment, all successful
executions prescribe a consistent next slot as a function of previously
read blocks. The resulting permutation works on the entire tape space.
Only its behavior along those executions is needed for correctness.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Composition Experiment Spec.TlsConn
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker}
  {u : Ω} {x : Observation} {z : Advice d} {seed : Bytes}

private theorem drop_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.map f).eraseIdx i = (xs.eraseIdx i).map f := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons a ys =>
      simp only [List.map_cons,List.eraseIdx_cons_succ,ih]

private theorem follows {select : ReadLog → Option Nat} {values : Nat → Bytes}
    {tr : ReadLog} {n : Nat} {seen : ReadLog} {ids : List Nat}
    (choose : ∀ pre x rest, tr = pre ++ x :: rest → select (seen ++ pre) = some x.1)
    (consistent : ∀ x ∈ tr, x.2 = values x.1)
    (nodup : (tr.map Prod.fst).Nodup) (subset : tr.map Prod.fst ⊆ ids)
    (enough : tr.length ≤ n) :
    tr.map Prod.snd <+: ScheduleTapes.read select n seen ids (ids.map values) := by
  induction tr generalizing n seen ids with
  | nil => exact List.nil_prefix
  | cons p tr ih =>
    obtain ⟨i,b⟩ := p
    have value : b = values i := consistent _ List.mem_cons_self
    subst b
    cases n with
    | zero => cases enough
    | succ n =>
      have next := choose [] _ tr rfl
      rw [List.append_nil] at next
      have free : i ∈ ids := subset List.mem_cons_self
      have inside := List.idxOf_lt_length_iff.mpr free
      have atID : ids[ids.idxOf i]? = some i := by
        rw [List.getElem?_eq_getElem inside,List.getElem_idxOf inside]
      have found : (ids.map values)[ids.idxOf i]? = some (values i) := by
        rw [List.getElem?_map,atID]
        rfl
      rw [List.map_cons, ScheduleTapes.read_step next free found,drop_map]
      obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nodup
      have remaining : tr.map Prod.fst ⊆ ids.eraseIdx (ids.idxOf i) := by
        intro j mem
        have present := subset (List.mem_cons_of_mem _ mem)
        have after := (ScheduleTapes.remove_perm atID).mem_iff.mpr present
        exact (List.mem_cons.mp after).resolve_left (fun eq => fresh (eq ▸ mem))
      have step (pre : ReadLog) (x : Nat × Bytes) (rest : ReadLog)
          (eq : tr = pre ++ x :: rest) :
          select ((seen ++ [(i,values i)]) ++ pre) = some x.1 := by
        rw [List.append_assoc]
        exact choose ((i,values i) :: pre) x rest (by rw [eq];rfl)
      obtain ⟨tail,h⟩ := ih step (fun x m => consistent x (List.mem_cons_of_mem _ m))
        unique remaining (Nat.le_of_succ_le_succ enough)
      exact ⟨tail,congrArg (List.cons (values i)) h⟩

@[expose] public def NextSlot (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (a : d.Attacker) (z : Advice d) (seed : Bytes) (seen : ReadLog) (id : Nat) : Prop :=
  ∃ (u : Ω) (x : Observation) (b : Bytes) (rest : ReadLog),
    d.law.support u ∧ advice d plan u = z ∧ en.seed u = seed ∧
    execute (spec d.address) (d.game.sample a u).input = .done x ∧
    (Call.connect,Result.ret 1) ∈ x.log ∧
    requested d plan a u x = seen ++ (id,b) :: rest

/-- A proof coupling, invisible to the player. An arbitrary choice among
executions gives the same next identifier whenever any execution exists. -/
@[expose] public noncomputable def order (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (z : Advice d) (seed : Bytes)
    (seen : ReadLog) : Option Nat :=
  if h : ∃ id, NextSlot d plan en a z seed seen id then some (Classical.choose h) else none

public theorem selects (env : Conditional.Environment d plan en q)
    {seen : ReadLog} {id : Nat} (h : NextSlot d plan en a z seed seen id) :
    order d plan en a z seed seen = some id := by
  have existsSlot : ∃ i, NextSlot d plan en a z seed seen i := ⟨id,h⟩
  rw [order,dite_eq_left existsSlot]
  obtain ⟨u,x,b,left,hu,zu,su,run,ok,first⟩ := Classical.choose_spec existsSlot
  obtain ⟨v,y,c,right,hv,zv,sv,run',ok',second⟩ := h
  exact congrArg some (common_prefix env hu hv (su.trans sv.symm) (zu.trans zv.symm)
    run run' ok ok' seen _ _ left right first second)

@[expose] public noncomputable def ordered (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (z : Advice d) (u : Ω) : List Bytes :=
  (scheduledOrder plan.slots en.signWidth (order d plan en a z (en.seed u))).apply
    (signingTapes d plan u)

/-- The prefix includes every actual signing attempt, even when signing
failed and produced no server log entry or network output. -/
public theorem ordered_prefix (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (fixed : advice d plan u = z)
    (run : execute (spec d.address) (d.game.sample a u).input = .done x)
    (ok : (Call.connect,Result.ret 1) ∈ x.log) :
    (requested d plan a u x).map Prod.snd <+: ordered d plan en a z u := by
  let tr := requested d plan a u x
  have valid : Valid plan (d.initial u) tr :=
    valid_reads env.server (d.game.script a u) (d.initial u) x.log
  have sub : tr.map Prod.fst ⊆ List.range plan.slots := by
    intro i mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (valid.2 x h).1
  have short := valid.1.length_le_of_subset sub
  rw [List.length_map,List.length_range] at short
  refine follows (select := order d plan en a z (en.seed u)) (seen := [])
    (values := plan.signCoins (d.initial u)) ?_ (fun x hx => (valid.2 x hx).2.2)
    valid.1 sub short
  rintro seen ⟨id,b⟩ rest eq
  exact selects env ⟨u,x,b,rest,hu,fixed,rfl,run,ok,eq⟩

public theorem ordered_law (env : Conditional.Environment d plan en q) (a : d.Attacker)
    (P : Advice d → Bytes → List Bytes → Prop) :
    d.law.probability (fun u => P (advice d plan u) (en.seed u)
      (ordered d plan en a (advice d plan u) u)) =
      d.law.probability (fun u => P (advice d plan u) (en.seed u) (signingTapes d plan u)) :=
  scheduled_law env.coins (order d plan en a) P

end TlsAuthentication.Foundations.Signatures.Order
