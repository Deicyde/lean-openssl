module

public import TlsAuthentication.Foundations.CaGateStep
public import TlsAuthentication.Foundations.CaGatePath
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.CaExecTape
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary

/-! # Uniform endpoint circuits for all CA replays

The four programs are chosen before the attack and the sample. Their
correctness applies to all service calls on a trace, including inactive
slots, resets and failed signing requests.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open Spec.TlsClient Service
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {width id : Nat}
  {sign : Signer} {cred : Key → Option Bytes} {p : PublicInput} {c : Cost.Code}
  {tape coins packet : Bytes} {slot : Slot} {m : Oracle.Move}
  {draft : Draft} {hello exchange choose : Cost.Code} {v : Observation}

variable {codes : Components}

@[expose] public def Uniform (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (codes : Components) :=
  ∀ u, d.law.support u → ∀ (a : d.Attacker) (v : Observation),
    AgreesAtVisits d plan en a u v
      (codes.step plan.slots (d.publicInput u) (d.server.credential (d.initial u)))

public theorem components_exist (env : Conditional.Environment d plan en q) :
    ∃ codes : Components, codes.Fits q.endpoint ∧ Uniform d plan en codes := by
  obtain ⟨choose,hello,hc,hh,route⟩ := gate_hello_issues env.server env.cost.size.routing
  obtain ⟨exchange,he,ex⟩ := responder_exists env.cost
  obtain ⟨sign,hs,sig⟩ := signer_exists env.cost
  let codes : Components := ⟨choose,hello,exchange,sign⟩
  refine ⟨codes,⟨hc,hh,he,hs⟩,?_⟩
  intro u hu a v id slot packet seen
  dsimp only
  apply Components.step_eq (codes := codes) (sig u hu) ex
  · intro hi
    rw [parts_eq env.coins hu hi]
    exact env.coins.lengths u hu id hi
  intro hi active
  obtain ⟨action,issued⟩ := route u hu a v id slot packet seen hi active
  rw [parts_eq env.coins hu hi]
  refine ⟨?_,issued⟩
  change readDirective (d.publicInput u) (choose.eval _) = _
  rw [action]
  apply read_directive (env.registry.handles u hu).1
  exact fun _ => visited_enrolled env.server hu seen hi active

public theorem Uniform.certificate (ok : Uniform d plan en codes)
    (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    {body : Bytes} {key : Key} (src : Cut.Source d plan q a z u body key) :
    certificateWith d.address d.limits (codes.step plan.slots) a.val en.signWidth z.1 z.2
      (authorityInput d.game en.book u) = some body := by
  obtain ⟨fixed,_,x,done,yes,_,_,_,_,_,cap,_,rfl,_⟩ := src
  exact certificate_with (step := codes.step plan.slots) env hu fixed done yes cap (ok u hu a x)

end TlsAuthentication.Foundations.Authority.Machine
