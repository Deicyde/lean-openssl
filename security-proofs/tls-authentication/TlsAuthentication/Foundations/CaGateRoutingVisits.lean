module

public import TlsAuthentication.Foundations.CaGateRouting
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Targets.Game
import all tls.Messages.Session
import all tls.Wire

/-!
# Evaluating the decoded hello at service requests

The same two bounded programs work at every visit. The service evidence
supplies the sizes used by the routing contract whenever an ordinary
ServerHello is needed. This includes a subsequent signing failure.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Experiment Circuit Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Service Channel Signatures.Order

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {cap : Nat}
  {srv : Server S} {s : S} {id : Nat} {slot : Slot} {draft : Draft}
  {reply : Bytes} {entries : History} {hello : Cost.Code}

attribute [local irreducible] Channel.serverExchange

/-- Preserve the original directive circuit together with the hello
circuit, before specializing to the actual server exchange. -/
public theorem gate_hello_visits (honest : HonestServer d.game plan)
    (routing : Cost.Routing d plan cap) :
    ∃ choose hello : Cost.Code, choose.size ≤ cap ∧ hello.size ≤ cap ∧
      ∀ u, d.law.support u → ∀ (a : d.Attacker) (v : Observation) (i : Nat) (slot : Slot)
        (bs : Bytes), (i,slot,bs) ∈ ServiceRun.actualVisits d plan a u v → i < plan.slots →
      let now := {slot with pending := slot.pending ++ bs}
      let p := d.publicInput u
      choose.eval (initialBits p ++ natBits i ++ Cost.slotBits now) =
        Cost.directive (plan.choose p i now) ∧
      ∀ draft, plan.choose p i now = .issue draft →
        ∀ random share : Bytes, random.length = 32 → share.length ≤ 65535 →
          gateHello hello p i now random share = some (plan.hello p now draft random share) := by
  obtain ⟨choose,code,price,fee,actual⟩ := ServiceRun.actual_routing honest routing
  refine ⟨choose,code,price,fee,?_⟩
  intro u hu a v i st bs seen hi
  obtain ⟨action,hello⟩ := actual u hu a v i st bs seen hi
  exact ⟨action,fun draft h random share n k =>
    gate_hello (hello draft h random share n k)⟩

/-- On an issued draft, the actual tape and selected client share
determine the public inputs for the hello circuit. The negotiated
message is returned even if the credential or signature later fails. -/
public theorem gate_hello_send (send : plan.Send srv s id slot draft reply entries)
    (run : ∀ random share : Bytes, random.length = 32 → share.length ≤ 65535 →
      gateHello hello (plan.profile s) id slot random share =
        some (plan.hello (plan.profile s) slot draft random share)) :
    ∃ offer client, Selected slot draft offer client ∧
      let tape := srv.ephemeral s id
      let random := tape.take 32
      ∀ share shared, serverExchange draft.group client.key_exchange.items
        ((tape.drop 32).take (serverWidth draft.group)) = some (share,shared) →
        random ≠ helloRetryRequestRandom.toList →
        let m := plan.hello (plan.profile s) slot draft random share
        gateHello hello (plan.profile s) id slot random share = some m ∧
          ∃ suite, Negotiated slot offer draft.group random share m suite := by
  obtain ⟨size,_,offer,client,selected,action⟩ := send
  refine ⟨offer,client,selected,?_⟩
  intro tape random share shared ok regular
  rw [ok] at action
  dsimp only at action
  rw [ite_eq_right regular] at action
  obtain ⟨suite,neg,_⟩ := action
  refine ⟨run _ _ ?_ ?_,suite,neg⟩
  · rw [show random = (srv.ephemeral s id).take 32 from rfl,List.length_take,size]
    decide
  obtain ⟨_,_,_,entry,_,_,_,_,_,_,_,_,eq,_⟩ := neg
  have bound := ServiceRun.share_size entry
  rw [eq] at bound
  omega

/-- One pair of programs for every issued request in the original traces,
without any extra bound on raw packets, server shares or retry history. -/
public theorem gate_hello_issues (honest : HonestServer d.game plan)
    (routing : Cost.Routing d plan cap) :
    ∃ choose hello : Cost.Code, choose.size ≤ cap ∧ hello.size ≤ cap ∧
      ∀ u, d.law.support u → ∀ (a : d.Attacker) (v : Observation) (i : Nat) (slot : Slot)
        (bs : Bytes), (i,slot,bs) ∈ ServiceRun.actualVisits d plan a u v →
      i < plan.slots → slot.consumed = false →
      let now := {slot with pending := slot.pending ++ bs}
      let p := d.publicInput u
      choose.eval (initialBits p ++ natBits i ++ Cost.slotBits now) =
        Cost.directive (plan.choose p i now) ∧
      ∀ draft, plan.choose p i now = .issue draft →
        ∃ offer client, Selected now draft offer client ∧
          let tape := d.server.ephemeral (d.initial u) i
          let random := tape.take 32
          ∀ share shared, serverExchange draft.group client.key_exchange.items
            ((tape.drop 32).take (serverWidth draft.group)) = some (share,shared) →
            random ≠ helloRetryRequestRandom.toList →
            let m := plan.hello p now draft random share
            gateHello hello p i now random share = some m ∧
              ∃ suite, Negotiated now offer draft.group random share m suite := by
  obtain ⟨choose,code,price,fee,actual⟩ := gate_hello_visits honest routing
  refine ⟨choose,code,price,fee,?_⟩
  intro u hu a v i st bs seen hi active
  obtain ⟨route,hello⟩ := actual u hu a v i st bs seen hi
  refine ⟨route,?_⟩
  intro draft chosen
  have steps := ServiceRun.visit_step honest (d.game.script a u) (d.game.initial u) v.log
  obtain ⟨profile,init⟩ := honest.initial u hu
  rw [funext init,profile] at steps
  obtain ⟨before,after,reply,entries,step,start,pub,tapes⟩ := steps i st bs seen
  unfold ServicePlan.Step at step
  rw [start,ite_eq_left ⟨hi,active⟩] at step
  have action := step.2.2.2.2.2
  change plan.profile before = d.publicInput u at pub
  rw [pub,chosen] at action
  have checked := gate_hello_send (hello := code) action.2 (by
    rw [pub]
    exact hello _ chosen)
  change d.game.server.ephemeral before = d.server.ephemeral (d.initial u) at tapes
  rw [tapes,pub] at checked
  exact checked

end TlsAuthentication.Foundations.Authority.Machine
