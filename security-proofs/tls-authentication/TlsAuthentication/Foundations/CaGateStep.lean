module

public import TlsAuthentication.Foundations.CaGateIssue
public import TlsAuthentication.Foundations.CaGateRoutingVisits
public import TlsAuthentication.Foundations.CaGateVisit
public import TlsAuthentication.Foundations.CaGateExchange
public import TlsAuthentication.Foundations.CaGateDirective
public import TlsAuthentication.Foundations.CaGatePlan
import all TlsAuthentication.Foundations.CaExecResponse
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignObsServer
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.ClientComp
import all TlsAuthentication.Foundations.Signatures

/-! # Service replay with four fixed endpoint circuits

Only the number of slots survives from the plan. The step reads the public
input, credentials and two independent tape segments, and returns both the
next slot and the exact packet sent to the calling program.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open Spec.TlsClient Service
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {width id : Nat}
  {sign : Signer} {cred : Key → Option Bytes} {p : PublicInput} {c : Cost.Code}
  {tape coins packet : Bytes} {slot : Slot} {m : Oracle.Move}
  {draft : Draft} {hello exchange choose : Cost.Code} {v : Observation}

attribute [local irreducible] Channel.serverExchange Service.sealRecords

public structure Components where
  choose : Cost.Code
  hello : Cost.Code
  exchange : Cost.Code
  sign : Cost.Code

variable {codes : Components}

@[expose] public def Components.Fits (codes : Components) (n : Nat) : Prop :=
  codes.choose.size ≤ n ∧ codes.hello.size ≤ n ∧ codes.exchange.size ≤ n ∧ codes.sign.size ≤ n

@[expose] public def Components.route (codes : Components) (p : PublicInput) (id : Nat)
    (slot : Slot) : Option Directive :=
  readDirective p (codes.choose.eval (initialBits p ++ natBits id ++ Cost.slotBits slot))

@[expose] public def Components.step (codes : Components) (slots : Nat) (p : PublicInput)
    (cred : Key → Option Bytes) (id : Nat) (tape coins : Bytes) (slot : Slot) (packet : Bytes) :
    Slot × Bytes :=
  if id < slots ∧ slot.consumed = false then
    let now := {slot with pending := slot.pending ++ packet}
    match codes.route p id now with
    | some .buffer => (now,[])
    | some .reject | none => ({consumed := true},[])
    | some (.retry first hrr) => ({retry := some (first,hrr)},clear hrr.toHandshake)
    | some (.issue draft) =>
      ({consumed := true},gateIssue codes.hello codes.exchange p id now draft tape
        (signature (signer codes.sign) p cred coins))
  else (slot,[])

@[expose] public def Routes (codes : Components) (plan : ServicePlan S) (p : PublicInput)
    (id : Nat) (slot : Slot) (tape : Bytes) :=
  codes.route p id slot = some (plan.choose p id slot) ∧
    ∀ draft, plan.choose p id slot = .issue draft → Ready plan codes.hello p id slot draft tape

public theorem Components.step_eq (sig : Implements codes.sign sign cred width)
    (ex : Responds codes.exchange)
    (sizes : id < plan.slots → tape.length = 96 ∧ coins.length = width)
    (routing : id < plan.slots → slot.consumed = false →
      Routes codes plan p id {slot with pending := slot.pending ++ packet} tape) :
    codes.step plan.slots p cred id tape coins slot packet =
      ((ServiceRun.advance plan p (ServiceRun.indices p) id tape slot packet).1,
        response plan sign p cred id tape coins slot packet) := by
  rw [← sig.response_eq (fun hi => (sizes hi).2)]
  unfold Components.step response ServiceRun.advance Observed.serviceBytes
  by_cases live : id < plan.slots ∧ slot.consumed = false
  · obtain ⟨route,ready⟩ := routing live.1 live.2
    simp only [ite_eq_left live,route]
    cases chosen : plan.choose p id {slot with pending := slot.pending ++ packet} with
    | buffer | reject | retry => rfl
    | issue draft =>
      dsimp only
      rw [gate_issue (ready draft chosen) ex (sizes live.1).1 _ rfl]
  · simp only [ite_eq_right live]

end TlsAuthentication.Foundations.Authority.Machine
