module

public import TlsAuthentication.Foundations.SessionSourceEmit
public import TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignGeneralVisible
import all TlsAuthentication.Foundations.SessionSourcePrepare
import all TlsAuthentication.Targets.Transcript
import all tls.Wire.Presentation
import all tls.Wire
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Records.Output
import all tls.Records.Keys
import all tls.KeySchedule

/-! # Exact encrypted service bytes from the signing reply

The shared secret is computed by the ordinary server exchange with the
fixed ephemeral tape. This stage only consumes that result, public
inputs and the signing oracle's output. The TLS record implementation
itself computes the ciphertext. This includes the retry transcript.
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


@[expose] public def sendBytes (slot : Slot) (draft : Draft) (hello : Incoming)
    (offer : ClientHello) (suite : Suite) (shared output : Bytes) : Bytes :=
  let src := prepare slot draft hello output
  let before : Session := {
    offer, suite, sharedSecret := shared
    helloTranscript := src.hellos suite
    serverMessages := src.headers.flatten }
  let key := before.serverHandshakeSecret
  clear hello.toHandshake ++ (sealRecords key 0 (src.parts suite (macKey key))).getD []

public theorem emit_bytes
    (emit : Emit srv st id slot draft offer hello suite shared coins output reply entries) :
    response entries = true :: octets output ∧
    sendBytes slot draft hello offer suite shared output = reply := by
  have saved := emit
  obtain ⟨cv,sig,fin,raw,_,_,_,_,out,_,_,_,_,_,_,_,_,_,log⟩ := emit
  have msg : response entries = true :: octets output := by
    rw [log]
    exact congrArg (fun x => true :: octets x) out
  let b := flight slot draft hello sig fin
  let real : Session := {
    offer, suite, sharedSecret := shared
    helloTranscript := b.helloBytes suite
    serverMessages := (messages b).dropLast.flatten }
  let peer : ServerSend := ⟨draft.name,draft.key,real,fin.toHandshake⟩
  have member : Targets.Entry.finish id peer ∈ entries := by
    rw [log]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨_,_,start,_,_,_,enc,full,made⟩ := emit_source saved member
  let src := prepare slot draft hello output
  let before : Session := {
    offer, suite, sharedSecret := shared
    helloTranscript := src.hellos suite
    serverMessages := src.headers.flatten }
  have sameKey : peer.beforeFinished.serverHandshakeSecret =
      before.serverHandshakeSecret := by
    change real.serverHandshakeSecret = before.serverHandshakeSecret
    change real.helloTranscript = src.hellos suite at start
    rw [Session.serverHandshakeSecret, start]
    rfl
  rw [sameKey] at made
  refine ⟨msg,?_⟩
  change clear hello.toHandshake ++ (sealRecords before.serverHandshakeSecret 0
    (src.parts suite (macKey before.serverHandshakeSecret))).getD [] = _
  rw [full,made,Option.getD_some]

end TlsAuthentication.Foundations.Signatures.Order.Observed
