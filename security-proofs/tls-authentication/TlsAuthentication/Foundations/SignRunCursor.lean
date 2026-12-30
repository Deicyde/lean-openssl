module

public import TlsAuthentication.Foundations.SignRunReplay
import all TlsAuthentication.Foundations.SignServiceActual
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all Spec

/-!
# Incremental signing queries

Earlier requests can be consumed one at a time using the public inputs.
Only the final query requires the selected slot's ephemeral bytes.
-/
namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Composition Experiment Spec.TlsConn Source Online Service

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {ω : Ω} {x : Observation}
  {i : Nat} {f : Frame S} {r : Round} {plan : ServicePlan S}
  {q : Resources} {en : Enrollment Ω} {z : Advice d}

@[expose] public def advanceSlots (plan : ServicePlan S) (p : PublicInput)
    (slots : Nat → Slot) (req : Request) : Nat → Slot :=
  update slots req.1 (advance plan p [] req.1 [] (slots req.1) req.2).1

@[expose] public def cached (plan : ServicePlan S) (p : PublicInput)
    (prior : List Request) : Nat → Slot :=
  prior.foldl (advanceSlots plan p) (fun _ => {})

public theorem cached_append (plan : ServicePlan S) (p : PublicInput)
    (prior : List Request) (now : Request) :
    cached plan p (prior ++ [now]) = advanceSlots plan p (cached plan p prior) now := by
  rw [cached,List.foldl_append]
  rfl

private theorem next_answer (plan : ServicePlan S) (p : PublicInput) (tape : Bytes)
    (prior : List Request) (now : Request) (slots : Nat → Slot) :
    (replay plan p (indices p) (chunk tape) slots (prior ++ [now]))[prior.length]?.getD idle =
      (advance plan p (indices p) now.1 (chunk tape now.1)
        ((prior.foldl (advanceSlots plan p) slots) now.1) now.2).2 := by
  induction prior generalizing slots with
  | nil =>
    obtain ⟨i,bs⟩ := now
    rw [List.nil_append,replay]
    dsimp only [List.foldl_nil]
    cases advance plan p (indices p) i (chunk tape i) (slots i) bs
    rfl
  | cons req tail ih =>
    obtain ⟨i,bs⟩ := req
    rw [List.cons_append,List.length_cons,replay,List.foldl_cons,advanceSlots]
    dsimp only
    rw [advance_slot plan p i (slots i) bs [] (indices p) [] (chunk tape i)]
    cases advance plan p (indices p) i (chunk tape i) (slots i) bs
    exact ih _

public theorem current_answer (plan : ServicePlan S) (p : PublicInput) (tape : Bytes)
    (prior : List Request) (now : Request) :
    askFrom plan p tape prior now =
      (advance plan p (indices p) now.1 (chunk tape now.1)
        (cached plan p prior now.1) now.2).2 :=
  next_answer plan p tape prior now _

private theorem services_length (rows : List (Round × Bits)) :
    (services rows).length ≤ rows.length := by
  induction rows with
  | nil => simp [services]
  | cons pair tail ih =>
    obtain ⟨r,h⟩ := pair
    rw [services,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · omega

public theorem request_bounds (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (round : a.val[i]? = some r)
    (position : (positions d a ω x)[i]? = some f) (server : control r f.past = 5) :
    let prior := requestsBefore a.val i (initialBits (d.publicInput ω)) f.past
    prior.length ≤ i ∧
      ((prior ++ [current r f.past]).flatMap Prod.snd).length ≤ d.limits.work / 24 := by
  dsimp only
  constructor
  · rw [requestsBefore,previous_exact position]
    refine Nat.le_trans (services_length _) ?_
    rw [List.length_zip,List.length_take]
    omega
  · obtain ⟨before,reply,after,cut,prior⟩ := request_split plan round position server
    have space := (actual_trace env.server hw a x).2.1
    rw [cut] at space
    rw [← prior,current]
    simp only [List.map_append,List.map_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.length_append,List.length_nil] at space ⊢
    omega

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
