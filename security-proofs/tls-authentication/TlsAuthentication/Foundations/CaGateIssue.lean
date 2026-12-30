module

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

/-! # One public exchange and one ServerHello per issued request

The prepared move and the reply builder share the parsed offer, exchange
and negotiated suite. Failed exchanges and the reserved random value
produce neither a signing request nor a response.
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

@[expose] public def prepareIssue (hello exchange : Cost.Code) (p : PublicInput) (id : Nat)
    (slot : Slot) (draft : Draft) (tape : Bytes) : Option (Oracle.Move × (Bytes → Bytes)) := do
  let offer ← clientHelloMessage (Wire.bytes draft.offer)
  let client ← (offeredShares offer).find? (fun k => k.group == draft.group)
  let (share,shared) ← responder exchange draft.group client.key_exchange.items
    ((tape.drop 32).take (Channel.serverWidth draft.group))
  if tape.take 32 = helloRetryRequestRandom.toList then none else
    let msg ← gateHello hello p id slot (tape.take 32) share
    let sh ← serverHelloOf (Wire.bytes msg.toHandshake)
    let suite ← Spec.Tls13.cipherSuiteOf? sh.cipher_suite
    let index := ServiceRun.leafIndex p (ServiceRun.indices p) draft.certificate
    return (⟨Signatures.tag draft.algorithm,index,signingInput slot draft msg suite,[]⟩,
      Observed.sendBytes slot draft msg offer suite shared)

@[expose] public def gateIssue (hello exchange : Cost.Code) (p : PublicInput) (id : Nat)
    (slot : Slot) (draft : Draft) (tape : Bytes) (answer : Oracle.Move → Option Bytes) : Bytes :=
  (do
    let (move,send) ← prepareIssue hello exchange p id slot draft tape
    let output ← answer move
    pure (send output) : Option Bytes).getD []

@[expose] public def Ready (plan : ServicePlan S) (hello : Cost.Code) (p : PublicInput)
    (id : Nat) (slot : Slot) (draft : Draft) (tape : Bytes) :=
  ∃ offer client, Selected slot draft offer client ∧
    ∀ share shared, Channel.serverExchange draft.group client.key_exchange.items
      ((tape.drop 32).take (Channel.serverWidth draft.group)) = some (share,shared) →
      tape.take 32 ≠ helloRetryRequestRandom.toList →
      let m := plan.hello p slot draft (tape.take 32) share
      gateHello hello p id slot (tape.take 32) share = some m ∧
        ∃ suite, Negotiated slot offer draft.group (tape.take 32) share m suite

public theorem gate_issue (ok : Ready plan hello p id slot draft tape)
    (ex : Responds exchange) (len : tape.length = 96) (answer : Oracle.Move → Option Bytes)
    (skip : answer idle = none) :
    gateIssue hello exchange p id slot draft tape answer =
      Observed.issueBytes plan p slot draft tape
        (answer ((ServiceRun.query plan p (ServiceRun.indices p) slot draft tape).getD idle)) := by
  obtain ⟨offer,client,selected,run⟩ := ok
  obtain ⟨_,read,_,_,group,_,pick,_⟩ := selected
  simp only [gateIssue,prepareIssue,ServiceRun.query,Observed.issueBytes,Option.bind_eq_bind,
    read,pick,Option.bind_some,ex.exchange_eq group client len]
  cases e : Channel.serverExchange draft.group client.key_exchange.items
    ((tape.drop 32).take (Channel.serverWidth draft.group)) with
  | none => simp [skip]
  | some pair =>
    obtain ⟨share,shared⟩ := pair
    by_cases reserved : tape.take 32 = helloRetryRequestRandom.toList
    · simp [reserved,skip]
    obtain ⟨helloOk,_,_,_,sh,_,msg,_,_,_,_,_,_,_,_,suite,_⟩ := run _ _ e reserved
    simp only [Option.bind_some,ite_eq_right reserved,helloOk,msg,suite,Pure.pure,Option.getD_some]

end TlsAuthentication.Foundations.Authority.Machine
