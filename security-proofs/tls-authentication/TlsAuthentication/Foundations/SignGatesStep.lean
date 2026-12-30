module

public import TlsAuthentication.Foundations.CaGateStep
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignObsServer
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.ClientComp

/-!
# Service actions in the signing simulation

Three public endpoint circuits prepare a move and a reply continuation.
The simulation has no credential, signing coins, or signing callback.
It receives the answer to its move only after the slot and the move are
fixed. An idle move must receive the absent answer.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Composition Experiment Service Spec.TlsConn Spec.Tlsext Spec.TlsClient
open Authority.Machine

variable {S : Type} {plan : ServicePlan S} {codes : Components} {id : Nat}
  {p : PublicInput} {slot : Slot} {draft : Draft} {tape packet : Bytes}
  {hello exchange : Cost.Code}

attribute [local irreducible] Channel.serverExchange Service.sealRecords

@[expose] public def publicIssue (hello exchange : Cost.Code) (p : PublicInput) (id : Nat)
    (slot : Slot) (draft : Draft) (tape : Bytes) : Oracle.Move × (Option Bytes → Bytes) :=
  match prepareIssue hello exchange p id slot draft tape with
  | none => (idle,fun _ => [])
  | some (move,send) => (move,fun answer => (answer.map send).getD [])

public theorem public_issue (ready : Ready plan hello p id slot draft tape)
    (ex : Responds exchange) (size : tape.length = 96) :
    let out := publicIssue hello exchange p id slot draft tape
    out.1 = (ServiceRun.query plan p (ServiceRun.indices p) slot draft tape).getD idle ∧
      ∀ answer : Option Bytes, (out.1 = idle → answer = none) →
        out.2 answer = issueBytes plan p slot draft tape answer := by
  obtain ⟨offer,client,selected,run⟩ := ready
  obtain ⟨_,read,_,_,group,_,pick,_⟩ := selected
  simp only [publicIssue,prepareIssue,ServiceRun.query,Option.bind_eq_bind,
    read,pick,Option.bind_some,ex.exchange_eq group client size]
  cases e : Channel.serverExchange draft.group client.key_exchange.items
    ((tape.drop 32).take (Channel.serverWidth draft.group)) with
  | none =>
    refine ⟨rfl,?_⟩
    intro answer skip
    rw [skip rfl]
    rfl
  | some pair =>
    obtain ⟨share,shared⟩ := pair
    by_cases reserved : tape.take 32 = helloRetryRequestRandom.toList
    · simp only [Option.bind_some,ite_eq_left reserved]
      refine ⟨rfl,?_⟩
      intro answer skip
      rw [skip trivial]
      rfl
    obtain ⟨helloOk,_,_,_,sh,_,msg,_,_,_,_,_,_,_,_,suite,_⟩ := run _ _ e reserved
    simp only [Option.bind_some,ite_eq_right reserved,helloOk,msg,suite,Pure.pure,
      Option.getD_some]
    refine ⟨trivial,?_⟩
    intro answer _
    cases answer with
    | none => rfl
    | some output =>
      simp only [issueBytes,Option.map_some,Option.getD_some,Option.bind_eq_bind,
        Option.bind_some,read,pick,e,msg,suite]
      rfl

@[expose] public def publicStep (codes : Components) (slots : Nat) (p : PublicInput)
    (id : Nat) (tape : Bytes) (slot : Slot) (packet : Bytes) :
    Slot × Oracle.Move × (Option Bytes → Bytes) :=
  if id < slots ∧ slot.consumed = false then
    let now := {slot with pending := slot.pending ++ packet}
    match codes.route p id now with
    | some .buffer => (now,idle,fun _ => [])
    | some .reject | none => ({consumed := true},idle,fun _ => [])
    | some (.retry first hrr) => ({retry := some (first,hrr)},idle,fun _ => clear hrr.toHandshake)
    | some (.issue d) =>
      ({consumed := true},publicIssue codes.hello codes.exchange p id now d tape)
  else (slot,idle,fun _ => [])

/-- Changing the signing circuit leaves the whole step function unchanged,
including the continuation for every possible answer. -/
public theorem public_step_sign (codes : Components) (sign : Cost.Code) :
    publicStep {codes with sign := sign} = publicStep codes := rfl

public theorem public_step (ex : Responds codes.exchange)
    (size : id < plan.slots → tape.length = 96)
    (routing : id < plan.slots → slot.consumed = false →
      Routes codes plan p id {slot with pending := slot.pending ++ packet} tape) :
    let a := publicStep codes plan.slots p id tape slot packet
    let b := ServiceRun.advance plan p (ServiceRun.indices p) id tape slot packet
    a.1 = b.1 ∧ a.2.1 = b.2 ∧ ∀ answer : Option Bytes,
      (a.2.1 = idle → answer = none) → a.2.2 answer = serviceBytes plan p id tape slot packet answer := by
  unfold publicStep ServiceRun.advance serviceBytes
  by_cases live : id < plan.slots ∧ slot.consumed = false
  · obtain ⟨route,ready⟩ := routing live.1 live.2
    simp only [ite_eq_left live,route]
    cases chosen : plan.choose p id {slot with pending := slot.pending ++ packet} with
    | buffer | reject | retry => exact ⟨rfl,rfl,fun _ _ => rfl⟩
    | issue d => exact ⟨rfl,public_issue (ready d chosen) ex (size live.1)⟩
  simp [live]

end TlsAuthentication.Foundations.Signatures.Order.Observed
