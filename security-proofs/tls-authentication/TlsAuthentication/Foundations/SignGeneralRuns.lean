module

public import TlsAuthentication.Foundations.SignGeneralStep

/-!
# Ordered signing attempts of the original adaptive script

The log records successful signatures only. The ordered attempt list
also retains calls whose signing algorithm fails. All identifiers are
in range, distinct and paired with their actual initial tape values.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Experiment Spec.TlsConn
open scoped Classical

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S}
  {s : S} {log : List (Call × Result)}

public abbrev ReadLog := List (Nat × Bytes)

@[expose] public noncomputable def reads (srv : Server S) (plan : ServicePlan S) :
    Script → S → List (Call × Result) → ReadLog
  | .stop, _, _ => []
  | .client _ _, _, [] => []
  | .client cmd next, s, (call,r) :: tail =>
    if call ≠ cmd.call ∨ (call,r) = (Call.connect, Result.ret 1) then []
    else reads srv plan (next r) s tail
  | .corrupt key next, s, log =>
    reads srv plan (next ((srv.credential s key).getD [])) s log
  | .server id packet next, s, log =>
    let (s',reply,_) := srv.receive s id packet
    let rest := reads srv plan (next reply) s' log
    if Reads srv plan s id packet then (id,plan.signCoins s id) :: rest else rest

@[expose] public def Valid (plan : ServicePlan S) (s : S) (xs : ReadLog) : Prop :=
  (xs.map Prod.fst).Nodup ∧ ∀ x ∈ xs,
    x.1 < plan.slots ∧ (plan.slot s x.1).consumed = false ∧ x.2 = plan.signCoins s x.1

public theorem valid_reads (honest : HonestServer g plan) (script : Script) (s : S)
    (log : List (Call × Result)) : Valid plan s (reads g.server plan script s log) := by
  have empty (s : S) : Valid plan s [] := ⟨.nil,fun _ h => (List.not_mem_nil h).elim⟩
  induction script generalizing s log with
  | stop => exact empty _
  | client cmd next ih =>
    cases log with
    | nil => exact empty _
    | cons x tail =>
      obtain ⟨call,r⟩ := x
      rw [reads]
      split
      · exact empty _
      · exact ih _ _ _
  | corrupt key next ih =>
    rw [reads]
    exact ih _ _ _
  | server id packet next ih =>
    obtain ⟨mid,reply,entries,step⟩ :
        ∃ s' r e, g.server.receive s id packet = (s',r,e) := ⟨_,_,_,rfl⟩
    have action := honest.transition _ _ _ _ _ _ step
    rw [reads,step]
    dsimp only
    obtain ⟨nodup,free⟩ := ih reply mid log
    have old : Valid plan s (reads g.server plan (next reply) mid log) := by
      refine ⟨nodup,?_⟩
      intro x mem
      obtain ⟨lt,live,eq⟩ := free x mem
      refine ⟨lt,?_,eq.trans (congrFun (coins_unchanged action) x.1)⟩
      cases used : (plan.slot s x.1).consumed with
      | false => rfl
      | true => exact Bool.noConfusion (live.symm.trans (preserves_consumed action used))
    split
    · rename_i read
      refine ⟨List.nodup_cons.mpr ⟨?_,nodup⟩,?_⟩
      · intro h
        obtain ⟨x,mem,eq⟩ := List.mem_map.mp h
        have pass := (free x mem).2.1
        rw [eq,read_consumes action read] at pass
        cases pass
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | seen
        · exact ⟨read.1,read.2.1,rfl⟩
        · exact old.2 x seen
    · exact old

/-- Two runs that agree so far must ask for the same next slot.
The definition permits a shorter run to stop before the other. -/
@[expose] public def Compatible (xs ys : ReadLog) : Prop :=
  ∀ seen x y rest later, xs = seen ++ x :: rest → ys = seen ++ y :: later → x.1 = y.1

public theorem Compatible.empty : Compatible [] [] := by
  intro seen x y rest later hx _
  cases seen <;> contradiction

public theorem Compatible.step {xs ys : ReadLog} {i : Nat} {a b : Bytes}
    (next : a = b → Compatible xs ys) : Compatible ((i,a) :: xs) ((i,b) :: ys) := by
  intro seen x y rest later hx hy
  cases seen with
  | nil =>
    rw [List.nil_append] at hx hy
    rw [← (List.cons.inj hx).1,← (List.cons.inj hy).1]
  | cons z prior =>
    obtain ⟨front,left⟩ := List.cons.inj hx
    obtain ⟨back,right⟩ := List.cons.inj hy
    exact next (Prod.mk.inj (front.trans back.symm)).2 prior x y rest later left right

end TlsAuthentication.Foundations.Signatures.Order
