module

public import TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all tls.Wire

/-!
# The two charged routing circuits apply to every actual service round

Track the pending input and the raw first offer underlying a saved
retry. Both are bounded by the original network capacity, even after
arbitrarily interleaved requests to other slots.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Experiment Service Spec.TlsConn

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S} {plan : ServicePlan S}
  {srv : Server S} {st mid : S} {id : Nat} {packet reply : Bytes} {entries : History}
  {a : d.Attacker} {ω : Ω} {cap n : Nat} {slot : Slot}

public abbrev Visit := Nat × Slot × Bytes

@[expose] public def visits (plan : ServicePlan S) (p : PublicInput) (indices : List Nat)
    (tapes : Nat → Bytes) : (Nat → Slot) → List Request → List Visit
  | _, [] => []
  | slots, (i,bs) :: tail =>
    let now := slots i
    let new := (advance plan p indices i (tapes i) now bs).1
    (i,now,bs) :: visits plan p indices tapes (update slots i new) tail

public theorem visit_replay (plan : ServicePlan S) (p : PublicInput) (indices : List Nat)
    (tapes : Nat → Bytes) (slots : Nat → Slot) (requests : List Request) :
    (visits plan p indices tapes slots requests).map (fun (i,start,bs) =>
      (advance plan p indices i (tapes i) start bs).2) =
      replay plan p indices tapes slots requests := by
  induction requests generalizing slots with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨i,bs⟩ := pair
    rw [visits,List.map_cons,replay]
    dsimp only
    cases advance plan p indices i (tapes i) (slots i) bs
    exact congrArg (List.cons _) (ih _)

private def ValidSlot (cap n : Nat) (slot : Slot) : Prop :=
  slot.pending.length + n ≤ cap ∧
    ∀ first hrr, slot.retry = some (first,hrr) →
      ∃ raw : Bytes, raw.length ≤ cap ∧ RetryStep {pending := raw} first hrr

private theorem weaken {m : Nat} (yes : ValidSlot cap n slot) (le : m ≤ n) :
    ValidSlot cap m slot :=
  ⟨Nat.le_trans (Nat.add_le_add_left le _) yes.1,yes.2⟩

private theorem next_slot (step : plan.Step srv st id packet mid reply entries)
    (valid : ∀ i, ValidSlot cap n (plan.slot st i)) (le : packet.length ≤ n) :
    ∀ i, ValidSlot cap (n - packet.length) (plan.slot mid i) := by
  intro i
  obtain ⟨bound,retry⟩ := valid id
  have space : n - packet.length ≤ cap := by omega
  unfold ServicePlan.Step at step
  split at step
  · rename_i enabled
    obtain ⟨_,_,_,_,others,action⟩ := step
    by_cases same : i = id
    · subst i
      split at action
      · rw [action.2.2]
        refine ⟨?_,retry⟩
        simp only [List.length_append]
        omega
      · rw [action.2.2]
        exact ⟨by simpa using space,by simp⟩
      · rename_i first hrr eq
        rw [action.2.2.2]
        refine ⟨by simpa using space,?_⟩
        intro one msg pair
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pair)
        refine ⟨(plan.slot st id).pending ++ packet,by rw [List.length_append]; omega,?_⟩
        have retryStep := action.1
        have none : (plan.slot st id).retry = none := retryStep.1
        simpa only [none,enabled.2] using retryStep
      · rw [action.1]
        exact ⟨by simpa using space,by simp⟩
    · rw [others i same]
      exact weaken (valid i) (Nat.sub_le _ _)
  · rw [step.1]
    exact weaken (valid i) (Nat.sub_le _ _)

private theorem visit_safe (honest : HonestServer g plan) (program : Script)
    (st : S) (log : List (Call × Result)) (traffic : TrafficWithin n program)
    (valid : ∀ i, ValidSlot cap n (plan.slot st i)) :
    let packets := (serviceRows g.server plan program st log).map Prod.fst
    let seen := visits plan (plan.profile st) (advice (plan.profile st)) (g.server.ephemeral st)
      (plan.slot st) packets
    ∀ i slot bs, (i,slot,bs) ∈ seen → ValidSlot cap bs.length slot := by
  induction program generalizing st log n with
  | stop => intro _ _ _ _ _ mem; exact (List.not_mem_nil mem).elim
  | corrupt key next ih => exact ih _ st log (traffic _) valid
  | client cmd next ih =>
    cases log with
    | nil => intro _ _ _ _ _ mem; exact (List.not_mem_nil mem).elim
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [serviceRows]
      split
      · intro _ _ _ _ _ mem; exact (List.not_mem_nil mem).elim
      · exact ih r st tail (traffic.2 r) (fun i => weaken (valid i) (Nat.sub_le _ _))
  | server i packet next ih =>
    obtain ⟨mid,reply,h,eq⟩ : ∃ mid reply h, g.server.receive st i packet = (mid,reply,h) := ⟨_,_,_,rfl⟩
    have step := honest.transition _ _ _ _ _ _ eq
    obtain ⟨profile,tapes,slots⟩ := persistent step
    have tail := ih reply mid log (traffic.2 reply) (next_slot step valid traffic.1)
    rw [profile,tapes] at tail
    rw [serviceRows,eq]
    simp only [List.map_cons,visits,step_eq step,slots]
    intro j now bs member
    rcases List.mem_cons.mp member with head | later
    · cases head
      exact weaken (valid _) traffic.1
    · exact tail j now bs later

@[expose] public noncomputable def actualVisits (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (ω : Ω) (v : Observation) : List Visit :=
  let service := serviceRows d.server plan (d.game.script a ω) (d.initial ω) v.log
  let p := d.publicInput ω
  visits plan p (advice p) (d.server.ephemeral (d.initial ω)) (fun _ => {}) (service.map Prod.fst)

/-- The same two bounded programs compute the exact routing and hello
encodings at all active visits. The raw buffer and retry history lengths
required by Routing follow from the network program's own size. -/
public theorem actual_routing (honest : HonestServer d.game plan)
    (routing : Cost.Routing d plan cap) :
    ∃ choose hello : Cost.Code, choose.size ≤ cap ∧ hello.size ≤ cap ∧
      ∀ ω, d.law.support ω → ∀ (a : d.Attacker) (v : Observation) (id : Nat) (slot : Slot) (bs : Bytes),
      (id,slot,bs) ∈ actualVisits d plan a ω v → id < plan.slots →
      let now := {slot with pending := slot.pending ++ bs}
      let p := d.publicInput ω
      let input := Circuit.initialBits p ++ Circuit.natBits id ++ Cost.slotBits now
      choose.eval input = Cost.directive (plan.choose p id now) ∧
      ∀ draft, plan.choose p id now = .issue draft →
        ∀ random share : Bytes, random.length = 32 → share.length ≤ 65535 →
          hello.eval (input ++ Circuit.octets random ++ Circuit.octets share) =
            Cost.incoming (plan.hello p now draft random share) := by
  obtain ⟨choose,hello,price,fee,correct⟩ := routing
  refine ⟨choose,hello,price,fee,?_⟩
  intro ω hw a v i slot bs member hi
  obtain ⟨profile,start⟩ := honest.initial ω hw
  have traffic : TrafficWithin (d.limits.work/24) (d.game.script a ω) :=
    branch_capacity a.property (d.publicInput ω) _
  have empty (j : Nat) : ValidSlot d.limits.work (d.limits.work/24)
      (plan.slot (d.game.initial ω) j) := by
    rw [start]
    constructor
    · simp; omega
    · simp
  have valid := visit_safe honest (d.game.script a ω) (d.game.initial ω) v.log traffic empty
  rw [profile,funext start] at valid
  obtain ⟨space,retry⟩ := valid i slot bs member
  refine correct ω hw i hi {slot with pending := slot.pending ++ bs} ?_ retry
  rw [List.length_append]
  exact space

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
