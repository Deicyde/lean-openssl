module

public import TlsAuthentication.Foundations.SignObsReply
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.ClientComp

/-! # Reconstruct the actual server reply without the credential

Use the challenge answer once, after the public route and exchange
are fixed. An absent signature produces an empty network response on
issue. Retry instead uses the public HelloRetryRequest. The new slot
and the query are determined before observing this answer.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Service Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open Origins.SessionCut.Batch

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {srv : Server S} {st mid : S} {slot : Slot} {draft : Draft} {p : PublicInput}
  {offer : ClientHello} {hello : Incoming} {suite : Suite}
  {shared coins output reply packet : Bytes} {entries : History} {id : Nat}

attribute [local irreducible] Service.sealRecords Channel.serverExchange


@[expose] public def issueBytes (plan : ServicePlan S) (p : PublicInput)
    (slot : Slot) (draft : Draft) (tape : Bytes) (answer : Option Bytes) : Bytes :=
  (do
    let output ← answer
    let offer ← clientHelloMessage (Wire.bytes draft.offer)
    let client ← (offeredShares offer).find? (fun k => k.group == draft.group)
    let (share,shared) ← Channel.serverExchange draft.group client.key_exchange.items
      ((tape.drop 32).take (Channel.serverWidth draft.group))
    let hello := plan.hello p slot draft (tape.take 32) share
    let sh ← serverHelloOf (Wire.bytes hello.toHandshake)
    let suite ← cipherSuiteOf? sh.cipher_suite
    return sendBytes slot draft hello offer suite shared output : Option Bytes).getD []

public theorem issued_bytes (send : plan.Send srv st id slot draft reply entries) (tail : Bits) :
    issueBytes plan (plan.profile st) slot draft (srv.ephemeral st id)
      (decode (response entries ++ tail)).1 = reply := by
  obtain ⟨_,_,offer,client,selected,action⟩ := send
  split at action
  · rw [action.1,action.2]; rfl
  rename_i share shared ex
  split at action
  · rw [action.1,action.2]; rfl
  obtain ⟨suite,neg,signed⟩ := action
  dsimp only at signed
  split at signed
  · rw [signed.1,signed.2]; rfl
  rename_i output signing
  obtain ⟨_,_,sh,_,hello,_,_,_,_,_,_,_,_,pick,_⟩ := neg
  obtain ⟨_,offerEq,_,_,_,_,clientEq,_⟩ := selected
  obtain ⟨out,eq⟩ := emit_bytes signed
  rw [out,decode_success]
  simp only [issueBytes,Option.bind_eq_bind,Option.bind_some,offerEq,clientEq,ex,hello,pick]
  exact eq

@[expose] public def serviceBytes (plan : ServicePlan S) (p : PublicInput) (id : Nat)
    (tape : Bytes) (slot : Slot) (packet : Bytes) (answer : Option Bytes) : Bytes :=
  if id < plan.slots ∧ slot.consumed = false then
    let now := {slot with pending := slot.pending ++ packet}
    match plan.choose p id now with
    | .buffer | .reject => []
    | .retry _ hrr => clear hrr.toHandshake
    | .issue draft => issueBytes plan p now draft tape answer
  else []

public theorem service_bytes (step : plan.Step srv st id packet mid reply entries)
    {tape : Bytes} (eph : id < plan.slots → tape = srv.ephemeral st id) (tail : Bits) :
    serviceBytes plan (plan.profile st) id tape (plan.slot st id) packet
      (decode (response entries ++ tail)).1 = reply := by
  unfold ServicePlan.Step at step
  unfold serviceBytes
  split at step
  · rename_i active
    rw [ite_eq_left active,eph active.1]
    obtain ⟨_,_,_,_,_,chosen⟩ := step
    dsimp only
    split at chosen
    · rename_i pick; rw [pick]; exact chosen.1.symm
    · rename_i pick; rw [pick]; exact chosen.1.symm
    · rename_i pick; rw [pick]; exact chosen.2.1.symm
    · rename_i draft pick; rw [pick]; exact issued_bytes chosen.2 tail
  rename_i off
  rw [ite_eq_right off]
  exact step.2.1.symm

end TlsAuthentication.Foundations.Signatures.Order.Observed
