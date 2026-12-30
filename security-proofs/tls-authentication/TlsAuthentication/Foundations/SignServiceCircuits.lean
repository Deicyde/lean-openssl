module

public import TlsAuthentication.Foundations.SignServiceActual
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session

/-!
# Bounded local computations in the service interpreter

At a real issue we obtain the encoded routing decision, exact selected
client share, exchange answer and, when reached, complete encoded hello.
The length conditions on both share directions follow from the parsed
TLS vectors. An exchange failure still has a well-defined circuit output.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Experiment Service Spec.TlsConn Spec.TlsClient Spec.Tlsext Channel

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources}

private theorem visit_step (honest : HonestServer g plan) (program : Script)
    (st : S) (log : List (Call × Result)) :
    let packets := (serviceRows g.server plan program st log).map Prod.fst
    let seen := visits plan (plan.profile st) (advice (plan.profile st)) (g.server.ephemeral st)
      (plan.slot st) packets
    ∀ i slot bs, (i,slot,bs) ∈ seen →
      ∃ before after reply entries, plan.Step g.server before i bs after reply entries ∧
        plan.slot before i = slot ∧ plan.profile before = plan.profile st ∧
        g.server.ephemeral before = g.server.ephemeral st := by
  induction program generalizing st log with
  | stop => simp [serviceRows,visits]
  | corrupt key next ih => exact ih _ _ _
  | client cmd next ih =>
    cases log with
    | nil => simp [serviceRows,visits]
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [serviceRows]
      split
      · simp [visits]
      · exact ih _ _ _
  | server i packet next ih =>
    obtain ⟨mid,reply,h,eq⟩ :
        ∃ mid reply h, g.server.receive st i packet = (mid,reply,h) := ⟨_,_,_,rfl⟩
    have step := honest.transition _ _ _ _ _ _ eq
    obtain ⟨profile,tapes,slots⟩ := persistent step
    have tail := ih reply mid log
    rw [profile,tapes] at tail
    rw [serviceRows,eq]
    simp only [List.map_cons,visits,step_eq step,slots]
    intro j now bs member
    rcases List.mem_cons.mp member with head | later
    · cases head
      exact ⟨_,_,_,_,step,rfl,rfl,rfl⟩
    · exact tail j now bs later

private theorem share_size (client : KeyShareEntry) :
    client.key_exchange.items.length < 2^16 := by
  have le := client.key_exchange.le_ceiling
  have flat : client.key_exchange.items.flatMap Codec.encode = client.key_exchange.items :=
    List.flatMap_singleton' _
  rw [flat] at le
  omega

public theorem local_circuits (honest : HonestServer d.game plan) (cost : Adequate d plan en q) :
    ∃ choose respond hello : Cost.Code, choose.size ≤ q.endpoint ∧
      respond.size ≤ q.endpoint ∧ hello.size ≤ q.endpoint ∧
      ∀ ω, d.law.support ω → ∀ (a : d.Attacker) (v : Observation) (id : Nat) (slot : Slot) (bs : Bytes),
      (id,slot,bs) ∈ actualVisits d plan a ω v → id < plan.slots → slot.consumed = false →
      let now := {slot with pending := slot.pending ++ bs}
      let p := d.publicInput ω
      let tape := (d.server.ephemeral (d.initial ω) id)
      let input := Circuit.initialBits p ++ Circuit.natBits id ++ Cost.slotBits now
      choose.eval input = Cost.directive (plan.choose p id now) ∧
      ∀ draft, plan.choose p id now = .issue draft →
        ∃ offer client, Selected now draft offer client ∧
          let coins := (tape.drop 32).take (serverWidth draft.group)
          let answer := serverExchange draft.group client.key_exchange.items coins
          respond.eval (Circuit.natBits draft.group.toNat ++
            Circuit.octets client.key_exchange.items ++ Circuit.octets coins) =
              Cost.optional (fun x => Circuit.octets x.1 ++ Circuit.octets x.2) answer ∧
          ∀ share shared, answer = some (share,shared) →
            tape.take 32 ≠ helloRetryRequestRandom.toList →
            hello.eval (input ++ Circuit.octets (tape.take 32) ++ Circuit.octets share) =
              Cost.incoming (plan.hello p now draft (tape.take 32) share) := by
  obtain ⟨choose,hello,cost1,cost3,routing⟩ := actual_routing honest cost.size.routing
  obtain ⟨_,respond,_,_,cost2,_,exchange⟩ := cost.exchange
  refine ⟨choose,respond,hello,cost1,cost2,cost3,?_⟩
  intro ω hw a v i slot bs member hi active
  obtain ⟨route,greeting⟩ := routing ω hw a v i slot bs member hi
  refine ⟨route,?_⟩
  intro draft chosen
  have visitsOk := visit_step honest (d.game.script a ω) (d.game.initial ω) v.log
  obtain ⟨profile,init⟩ := honest.initial ω hw
  rw [funext init,profile] at visitsOk
  obtain ⟨before,after,reply,h,step,start,pub,tapes⟩ := visitsOk i slot bs member
  unfold ServicePlan.Step at step
  rw [start,ite_eq_left ⟨hi,active⟩] at step
  have action := step.2.2.2.2.2
  change plan.profile before = d.publicInput ω at pub
  rw [pub,chosen] at action
  obtain ⟨_,len,_,offer,client,selected,sent⟩ := action
  refine ⟨offer,client,selected,?_⟩
  change d.game.server.ephemeral before = d.server.ephemeral (d.initial ω) at tapes
  rw [tapes] at len sent
  have group := selected.2.2.2.2.1
  have respondOk := (exchange draft.group group
    (List.replicate (clientWidth draft.group) 0) (List.length_replicate ..)).2.1
  refine ⟨respondOk _ _ (share_size client) ?_,?_⟩
  · rw [List.length_take,List.length_drop,len]
    unfold serverWidth
    split <;> decide
  · intro share shared ok regular
    rw [ok] at sent
    dsimp only at sent
    rw [ite_eq_right regular] at sent
    obtain ⟨_,neg,_⟩ := sent
    obtain ⟨_,_,_,entry,_,_,_,_,_,_,_,_,eq,_⟩ := neg
    have size := share_size entry
    rw [eq] at size
    exact greeting _ chosen _ _ (by rw [List.length_take,len]; decide)
      (by omega)

private theorem advance_slot (plan : ServicePlan S) (p : PublicInput) (id : Nat)
    (slot : Slot) (bs : Bytes) (indices indices' : List Nat) (tape tape' : Bytes) :
    (advance plan p indices id tape slot bs).1 =
      (advance plan p indices' id tape' slot bs).1 := by
  unfold advance
  split
  · dsimp only; split <;> rfl
  · rfl

/-- The inputs of the charged programs can themselves be found without
any ephemeral or directory-index data. Only the public profile and the
ordered service requests enter this reconstruction. -/
public theorem visit_inputs (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (ω : Ω) (v : Observation) :
    let service := serviceRows d.server plan (d.game.script a ω) (d.initial ω) v.log
    visits plan (d.publicInput ω) [] (fun _ => []) (fun _ => {}) (service.map Prod.fst) =
      actualVisits d plan a ω v := by
  have same (p : PublicInput) (tape : Nat → Bytes) (slots : Nat → Slot) (xs : List Request) :
      visits plan p [] (fun _ => []) slots xs =
        visits plan p (advice p) tape slots xs := by
    induction xs generalizing slots with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨i,bs⟩ := x
      rw [visits,visits]
      rw [advance_slot plan p i (slots i) bs [] (advice p) [] (tape i),ih]
  exact same _ _ _ _

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
