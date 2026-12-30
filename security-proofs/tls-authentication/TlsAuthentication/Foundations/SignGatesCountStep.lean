module

public import TlsAuthentication.Foundations.SignGatesStep
public import TlsAuthentication.Foundations.SignGatesPlan
import all TlsAuthentication.Foundations.CaGateIssue
import all TlsAuthentication.Foundations.SignObsServer
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.Service
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Public circuit calls in a single service visit

Record each public component at the point of its invocation. A failed
exchange or reserved random value skips the hello circuit. The returned
continuation uses the prepared reply without further component calls.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Composition Experiment Service Spec.TlsConn Spec.Tlsext Spec.TlsClient
open Authority.Machine

attribute [local irreducible] responder gateHello clientHelloMessage

@[expose] public def issueTrace (hello exchange : Cost.Code) (p : PublicInput) (id : Nat)
    (slot : Slot) (draft : Draft) (tape : Bytes) :
    (Oracle.Move × (Option Bytes → Bytes)) × List Cost.Code :=
  let skip : Oracle.Move × (Option Bytes → Bytes) := (idle,fun _ => [])
  match clientHelloMessage (Wire.bytes draft.offer) with
  | none => (skip,[])
  | some offer =>
    match (offeredShares offer).find? (fun k => k.group == draft.group) with
    | none => (skip,[])
    | some client =>
      match responder exchange draft.group client.key_exchange.items
          ((tape.drop 32).take (Channel.serverWidth draft.group)) with
      | none => (skip,[exchange])
      | some (share,shared) =>
        if tape.take 32 = helloRetryRequestRandom.toList then (skip,[exchange])
        else
          let ready : Option (Oracle.Move × (Bytes → Bytes)) := do
            let msg ← gateHello hello p id slot (tape.take 32) share
            let sh ← serverHelloOf (Wire.bytes msg.toHandshake)
            let suite ← Spec.Tls13.cipherSuiteOf? sh.cipher_suite
            let index := ServiceRun.leafIndex p (ServiceRun.indices p) draft.certificate
            return (⟨Signatures.tag draft.algorithm,index,signingInput slot draft msg suite,[]⟩,
              sendBytes slot draft msg offer suite shared)
          let out := match ready with
            | none => skip
            | some (move,send) => (move,fun answer => (answer.map send).getD [])
          (out,[exchange,hello])

private theorem issue_trace (hello exchange : Cost.Code) (p : PublicInput) (id : Nat)
    (slot : Slot) (draft : Draft) (tape : Bytes) :
    let run := issueTrace hello exchange p id slot draft tape
    run.1 = publicIssue hello exchange p id slot draft tape ∧ run.2.length ≤ 2 := by
  simp only [issueTrace,publicIssue,prepareIssue,Option.bind_eq_bind]
  cases clientHelloMessage (Wire.bytes draft.offer) with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some offer =>
    simp only [Option.bind_some]
    cases (offeredShares offer).find? (fun k => k.group == draft.group) with
    | none => exact ⟨rfl,Nat.zero_le _⟩
    | some client =>
      simp only [Option.bind_some]
      cases responder exchange draft.group client.key_exchange.items
          ((tape.drop 32).take (Channel.serverWidth draft.group)) with
      | none => exact ⟨rfl,by simp⟩
      | some pair =>
        cases pair
        simp only [Option.bind_some]
        split <;> exact ⟨rfl,by simp⟩

@[expose] public def stepTrace (codes : Components) (slots : Nat) (p : PublicInput)
    (id : Nat) (tape : Bytes) (slot : Slot) (packet : Bytes) :
    (Slot × Oracle.Move × (Option Bytes → Bytes)) × List Cost.Code :=
  if id < slots ∧ slot.consumed = false then
    let now := {slot with pending := slot.pending ++ packet}
    match codes.route p id now with
    | some .buffer => ((now,idle,fun _ => []),[codes.choose])
    | some .reject | none => (({consumed := true},idle,fun _ => []),[codes.choose])
    | some (.retry first hrr) =>
      (({retry := some (first,hrr)},idle,fun _ => clear hrr.toHandshake),[codes.choose])
    | some (.issue d) =>
      let run := issueTrace codes.hello codes.exchange p id now d tape
      (({consumed := true},run.1),codes.choose :: run.2)
  else ((slot,idle,fun _ => []),[])

public theorem step_trace (codes : Components) (slots : Nat) (p : PublicInput)
    (id : Nat) (tape : Bytes) (slot : Slot) (packet : Bytes) :
    let run := stepTrace codes slots p id tape slot packet
    run.1 = publicStep codes slots p id tape slot packet ∧ run.2.length ≤ 3 := by
  simp only [stepTrace,publicStep]
  split
  · cases codes.route p id {slot with pending := slot.pending ++ packet} with
    | none => exact ⟨rfl,by simp⟩
    | some dir =>
      cases dir with
      | buffer | reject | retry => exact ⟨rfl,by simp⟩
      | issue draft =>
        obtain ⟨same,le⟩ := issue_trace codes.hello codes.exchange p id
          {slot with pending := slot.pending ++ packet} draft tape
        simp only [same]
        exact ⟨trivial,Nat.succ_le_succ le⟩
  exact ⟨rfl,by simp⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
