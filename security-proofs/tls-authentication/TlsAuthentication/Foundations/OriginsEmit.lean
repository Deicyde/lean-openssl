module

public import TlsAuthentication.Foundations.OriginsSlots
public import TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Witness.ClientRecords
import all tls.Messages.Session
import all tls.Records.Output
import all tls.Wire

/-!
# The final transition yields an issued server flight

Recover the protected messages and their exact ordering from the service's
seal operation. The exchange witness refers to the initial server coins.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Service
open Witness.Site.Direct

attribute [local irreducible] Service.sealRecords Session.serverHandshakeSecret
  Channel.serverExchange

variable {S : Type} {srv : Server S} {initial s : S} {h : History} {id : Nat}
  {slot : Slot} {d : Draft} {entries : History} {reply : Bytes}

@[expose] public def Origin (srv : Server S) (initial : S) (h : History)
    (id : Nat) (peer : ServerSend) : Prop :=
  ∃ b, Issued h id peer b ∧
    let session := peer.beforeFinished
    srv.keyExchange (srv.ephemeral initial id) b.outboundClear b.inboundClear =
      some (session.offer,session.suite,session.sharedSecret)

public theorem Origin.append {peer : ServerSend}
    (origin : Origin srv initial h id peer) (more : History) :
    Origin srv initial (h ++ more) id peer := by
  obtain ⟨b,⟨valid,fin,last,start,through,pre,between,after,op,cv,reply,rfl,props⟩,exchange⟩ := origin
  exact ⟨b,⟨valid,fin,last,start,through,pre,between,after ++ more,op,cv,reply,
    List.append_assoc ..,props⟩,exchange⟩

public theorem Origin.exchange {peer : ServerSend} {b : Wire}
    (origin : Origin srv initial h id peer) (issued : Issued h id peer b) :
    let session := peer.beforeFinished
    srv.keyExchange (srv.ephemeral initial id) b.outboundClear b.inboundClear =
      some (session.offer,session.suite,session.sharedSecret) := by
  obtain ⟨other,sent,exchange⟩ := origin
  obtain ⟨i,o⟩ := streams issued sent
  rw [i,o]
  exact exchange

/-- A Send either logs nothing or releases the signature and Finished together. -/
public inductive Release (srv : Server S) (initial : S) (pre : History) (id : Nat)
    (reply : Bytes) : History → Prop where
  | silent : Release srv initial pre id reply []
  | issued (op : Signing) (peer : ServerSend)
      (origin : Origin srv initial (pre ++ [.sign op,.finish id peer,.output id reply]) id peer) :
      Release srv initial pre id reply [.sign op,.finish id peer]

private theorem transcript (b : Wire) (suite : Spec.Tls13.Suite) :
    b.helloBytes suite ++ (messages b).dropLast.flatten = b.throughSignature suite := by
  unfold Wire.throughSignature Wire.throughCertificate Wire.beforeCertificate Service.messages
  cases b.request <;> simp [List.append_assoc]

private theorem release_emit {offer : ClientHello} {hello : Incoming}
    {suite : Spec.Tls13.Suite} {shared coins output : Bytes}
    (persistent : srv.ephemeral s = srv.ephemeral initial)
    (p : Pending h id slot) (read : ClearRecords slot.pending (Wire.bytes d.offer))
    (size : (Wire.bytes hello.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength)
    (emitted : Emit srv s id slot d offer hello suite shared coins output reply entries) :
    Release srv initial h id reply entries := by
  obtain ⟨cv,signature,finished,ciphertext,valid,_,key,signed,_,_,alg,_,parsed,
    verified,body,_,sealedOk,resp,log⟩ := emitted
  let b := flight slot d hello signature finished
  let op : Signing := ⟨id,d.key,d.algorithm,signingInput slot d hello suite,coins,cv.signature.items⟩
  obtain ⟨received,helloClear⟩ := p.hellos d hello signature finished read size
  have records := opens_sealed _ _ _ _ sealedOk
  rw [messages_join] at records
  rw [log]
  apply Release.issued
  refine ⟨b,?_,?_⟩
  · refine ⟨valid,⟨valid.2.2.2.2.2.2.2.1,body⟩,rfl,rfl,transcript b suite,
      h,[],[],op,cv,reply,?_,received,rfl,rfl,parsed,alg.symm,signed.symm,rfl,verified,
      clear hello.toHandshake,ciphertext,[],?_,?_,records⟩
    · simp [op,List.append_assoc]
    · rw [List.append_nil]; exact resp
    · rw [List.append_nil]; exact helloClear
  · rw [← persistent]
    exact key

public theorem release_send {plan : ServicePlan S}
    (persistent : srv.ephemeral s = srv.ephemeral initial)
    (p : Pending h id slot)
    (sent : plan.Send srv s id slot d reply entries) :
    Release srv initial h id reply entries := by
  obtain ⟨_,_,_,_,selected,exchange⟩ := sent
  split at exchange
  · rw [exchange.2]; exact .silent
  split at exchange
  · rw [exchange.2]; exact .silent
  obtain ⟨suite,negotiated,issued⟩ := exchange
  dsimp only at issued
  split at issued
  · rw [issued.2]; exact .silent
  exact release_emit persistent p selected.1 negotiated.1 issued

end TlsAuthentication.Foundations.Origins
