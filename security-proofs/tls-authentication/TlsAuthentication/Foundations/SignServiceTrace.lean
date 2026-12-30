module

public import TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all tls.Wire

/-!
# Causal replay of every signing-game service round

The transcript used by the interpreter contains only service requests.
Public state, tie-break integers and the independent ephemeral tapes are
fixed before any query. The input can end at any request, before the
corresponding signature is computed.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Experiment Service Spec.TlsConn

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S} {plan : ServicePlan S}
  {srv : Server S} {st mid : S} {id : Nat} {packet reply : Bytes} {entries : History}
  {a : d.Attacker} {ω : Ω}

public abbrev Request := Nat × Bytes

@[expose] public def update (slots : Nat → Slot) (id : Nat) (next : Slot) : Nat → Slot :=
  fun j => if j = id then next else slots j

@[expose] public def replay (plan : ServicePlan S) (p : PublicInput) (indices : List Nat)
    (tapes : Nat → Bytes) : (Nat → Slot) → List Request → List Oracle.Move
  | _, [] => []
  | slots, (id,packet) :: tail =>
    let (next,move) := advance plan p indices id (tapes id) (slots id) packet
    move :: replay plan p indices tapes (update slots id next) tail

public theorem replay_prefix (plan : ServicePlan S) (p : PublicInput) (indices : List Nat)
    (tapes : Nat → Bytes) (slots : Nat → Slot) (before after : List Request) :
    replay plan p indices tapes slots before <+: replay plan p indices tapes slots (before ++ after) := by
  induction before generalizing slots with
  | nil => exact ⟨_,rfl⟩
  | cons r rs ih =>
    obtain ⟨i,packet⟩ := r
    rw [List.cons_append,replay,replay]
    cases advance plan p indices i (tapes i) (slots i) packet with
    | mk next move =>
      obtain ⟨later,eq⟩ := ih (update slots i next)
      exact ⟨later,congrArg (List.cons _) eq⟩

/-- Project precisely the server nodes on this path of the actual script.
The first component is the complete request. The second records the
existing signing-game question and observed response. -/
@[expose] public noncomputable def serviceRows (srv : Server S) (plan : ServicePlan S) :
    Script → S → List (Call × Result) → List (Request × Row)
  | .stop,_,_ => []
  | .client _ _,_,[] => []
  | .client cmd next,s,(call,r) :: tail =>
    if call ≠ cmd.call ∨ (call,r) = (Call.connect,Result.ret 1) then []
    else serviceRows srv plan (next r) s tail
  | .corrupt key next,s,log =>
    serviceRows srv plan (next ((srv.credential s key).getD [])) s log
  | .server i packet next,s,log =>
    let (mid,reply,entries) := srv.receive s i packet
    ((i,packet),question srv plan s i packet,response entries) ::
      serviceRows srv plan (next reply) mid log

public theorem subrows (srv : Server S) (plan : ServicePlan S) (program : Script)
    (st : S) (log : List (Call × Result)) :
    List.Sublist ((serviceRows srv plan program st log).map Prod.snd) (rows srv plan program st log) := by
  induction program generalizing st log with
  | stop => exact .slnil
  | corrupt key next ih => exact .cons _ (ih _ _ _)
  | client cmd next ih =>
    cases log with
    | nil => exact .slnil
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [serviceRows,rows]
      split
      · exact .cons _ .slnil
      · exact .cons _ (ih _ _ _)
  | server i packet next ih =>
    rw [serviceRows,rows]
    obtain ⟨mid,reply,h,eq⟩ : ∃ mid reply h, srv.receive st i packet = (mid,reply,h) := ⟨_,_,_,rfl⟩
    rw [eq]
    exact .cons_cons _ (ih _ _ _)

private theorem persistent (step : plan.Step srv st id packet mid reply entries) :
    plan.profile mid = plan.profile st ∧ srv.ephemeral mid = srv.ephemeral st ∧
    update (plan.slot st) id (plan.slot mid id) = plan.slot mid := by
  unfold ServicePlan.Step at step
  split at step
  · refine ⟨step.1,step.2.2.1,?_⟩
    funext j
    unfold update
    split
    · rename_i h; rw [h]
    · rename_i h; exact (step.2.2.2.2.1 j h).symm
  · obtain ⟨rfl,_,_⟩ := step
    exact ⟨rfl,rfl,by funext j; unfold update; split <;> simp_all⟩

public theorem trace (honest : HonestServer g plan) (program : Script)
    (st : S) (log : List (Call × Result)) :
    let service := serviceRows g.server plan program st log
    replay plan (plan.profile st) (advice (plan.profile st)) (g.server.ephemeral st)
      (plan.slot st) (service.map Prod.fst) = service.map (fun pair => pair.2.1) := by
  induction program generalizing st log with
  | stop => rfl
  | corrupt key next ih => exact ih _ _ _
  | client cmd next ih =>
    cases log with
    | nil => rfl
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [serviceRows]
      split
      · rfl
      · exact ih _ _ _
  | server i packet next ih =>
    obtain ⟨mid,reply,h,eq⟩ : ∃ mid reply h, g.server.receive st i packet = (mid,reply,h) := ⟨_,_,_,rfl⟩
    have step := honest.transition _ _ _ _ _ _ eq
    obtain ⟨profile,tapes,slots⟩ := persistent step
    have tail := ih reply mid log
    rw [profile,tapes] at tail
    rw [serviceRows,eq]
    simp only [List.map_cons,replay,step_eq step,slots]
    exact congrArg (List.cons _) tail

public theorem request_size {program : Script} {n : Nat} (bound : TrafficWithin n program)
    (srv : Server S) (plan : ServicePlan S) (st : S) (log : List (Call × Result)) :
    let service := serviceRows srv plan program st log
    ((service.map Prod.fst).flatMap Prod.snd).length ≤ n := by
  induction program generalizing st log n with
  | stop => exact Nat.zero_le _
  | corrupt key next ih => exact ih _ (bound _) _ _
  | client cmd next ih =>
    cases log with
    | nil => exact Nat.zero_le _
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [serviceRows]
      split
      · exact Nat.zero_le _
      · exact Nat.le_trans (ih r (bound.2 r) st tail) (Nat.sub_le _ _)
  | server i packet next ih =>
    obtain ⟨mid,reply,h,eq⟩ : ∃ mid reply h, srv.receive st i packet = (mid,reply,h) := ⟨_,_,_,rfl⟩
    rw [serviceRows,eq]
    simp only [List.map_cons,List.flatMap_cons,List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (ih reply (bound.2 reply) mid log) _)
      (Nat.le_of_eq (Nat.add_sub_of_le bound.1))

public theorem actual_trace (honest : HonestServer d.game plan) (hw : d.law.support ω)
    (a : d.Attacker) (v : Observation) :
    let p := d.publicInput ω
    let service := serviceRows d.server plan (d.game.script a ω) (d.initial ω) v.log
    let packets := service.map Prod.fst
    List.Sublist (service.map Prod.snd) (actualRows d plan a ω v) ∧
    (packets.flatMap Prod.snd).length ≤ d.limits.work / 24 ∧
    replay plan p (advice p) (d.server.ephemeral (d.initial ω)) (fun _ => {}) packets =
      service.map (fun pair => pair.2.1) := by
  obtain ⟨publicEq,initial⟩ := honest.initial ω hw
  have exact := trace honest (d.game.script a ω) (d.game.initial ω) v.log
  have capacity : TrafficWithin (d.limits.work / 24) (d.game.script a ω) :=
    branch_capacity a.property (d.publicInput ω) _
  rw [publicEq,funext initial] at exact
  exact ⟨subrows _ _ _ _ _,request_size capacity _ _ _ _,exact⟩

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
