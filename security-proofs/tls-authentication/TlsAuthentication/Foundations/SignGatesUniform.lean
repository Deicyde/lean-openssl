module

public import TlsAuthentication.Foundations.CaGateStep
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary

/-!
# Uniform routing and exchange for observed service visits

The same public programs apply to every supported sample and every
active visit. The signing field is unused here and holds the chooser,
so this construction requires no circuit for a private signing key.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Experiment Authority.Machine

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources}

@[expose] public def RoutesAtVisits (d : Deployment Ω S) (plan : ServicePlan S)
    (codes : Components) : Prop :=
  ∀ u, d.law.support u → ∀ (a : d.Attacker) (v : Observation) (i : Nat)
    (slot : Service.Slot) (packet : Bytes),
    (i,slot,packet) ∈ ServiceRun.actualVisits d plan a u v →
    i < plan.slots → slot.consumed = false →
    Routes codes plan (d.publicInput u) i {slot with pending := slot.pending ++ packet}
      (d.server.ephemeral (d.initial u) i)

public theorem routes_exist (env : Conditional.Environment d plan en q) :
    ∃ codes : Components, codes.Fits q.endpoint ∧ Responds codes.exchange ∧
      RoutesAtVisits d plan codes := by
  obtain ⟨choose,hello,hc,hh,route⟩ := gate_hello_issues env.server env.cost.size.routing
  obtain ⟨exchange,he,ex⟩ := responder_exists env.cost
  let codes : Components := ⟨choose,hello,exchange,choose⟩
  refine ⟨codes,⟨hc,hh,he,hc⟩,ex,?_⟩
  intro u hu a v i slot packet seen hi active
  obtain ⟨action,issued⟩ := route u hu a v i slot packet seen hi active
  refine ⟨?_,issued⟩
  change readDirective (d.publicInput u) (choose.eval _) = _
  rw [action]
  apply read_directive (env.registry.handles u hu).1
  exact fun _ => visited_enrolled env.server hu seen hi active

end TlsAuthentication.Foundations.Signatures.Order.Observed
