module

public import TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary

/-!
# Issued drafts at actual service visits

A visit records the slot before appending its packet. Recover the corresponding
send from the service step, keeping the profile and ephemeral tape of the
initial state. Enrollment and selection hold even when the exchange fails.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Experiment Service Signatures.Order

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {u : Ω}
  {a : d.Attacker} {v : Observation} {i : Nat} {slot : Slot} {bs : Bytes} {draft : Draft}

public theorem visited_send (honest : HonestServer d.game plan) (hu : d.law.support u)
    (seen : (i,slot,bs) ∈ ServiceRun.actualVisits d plan a u v)
    (hi : i < plan.slots) (active : slot.consumed = false)
    (chosen : plan.choose (d.publicInput u) i {slot with pending := slot.pending ++ bs} =
      .issue draft) :
    ∃ before reply entries, plan.profile before = d.publicInput u ∧
      d.server.ephemeral before = d.server.ephemeral (d.initial u) ∧
      plan.Send d.server before i {slot with pending := slot.pending ++ bs} draft reply entries := by
  have steps := ServiceRun.visit_step honest (d.game.script a u) (d.game.initial u) v.log
  obtain ⟨profile,init⟩ := honest.initial u hu
  rw [funext init,profile] at steps
  obtain ⟨before,after,reply,entries,step,start,pub,tapes⟩ := steps i slot bs seen
  unfold ServicePlan.Step at step
  rw [start,ite_eq_left ⟨hi,active⟩] at step
  have action := step.2.2.2.2.2
  change plan.profile before = d.publicInput u at pub
  rw [pub,chosen] at action
  exact ⟨before,reply,entries,pub,tapes,action.2⟩

public theorem visited_enrolled (honest : HonestServer d.game plan) (hu : d.law.support u)
    (seen : (i,slot,bs) ∈ ServiceRun.actualVisits d plan a u v)
    (hi : i < plan.slots) (active : slot.consumed = false)
    (chosen : plan.choose (d.publicInput u) i {slot with pending := slot.pending ++ bs} =
      .issue draft) :
    Enrolled (d.publicInput u) draft := by
  obtain ⟨_,_,_,pub,_,send⟩ := visited_send honest hu seen hi active chosen
  rw [← pub]
  exact send.2.1

public theorem visited_selected (honest : HonestServer d.game plan) (hu : d.law.support u)
    (seen : (i,slot,bs) ∈ ServiceRun.actualVisits d plan a u v)
    (hi : i < plan.slots) (active : slot.consumed = false)
    (chosen : plan.choose (d.publicInput u) i {slot with pending := slot.pending ++ bs} =
      .issue draft) :
    (d.server.ephemeral (d.initial u) i).length = 96 ∧
      ∃ offer client, Selected {slot with pending := slot.pending ++ bs} draft offer client := by
  obtain ⟨_,_,_,_,tapes,len,_,offer,client,selected,_⟩ :=
    visited_send honest hu seen hi active chosen
  rw [tapes] at len
  exact ⟨len,offer,client,selected⟩

end TlsAuthentication.Foundations.Authority.Machine
