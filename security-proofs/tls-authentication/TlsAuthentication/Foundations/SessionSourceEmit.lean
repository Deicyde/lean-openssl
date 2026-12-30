module

public import TlsAuthentication.Foundations.SessionSourcePrepare
import all TlsAuthentication.Foundations.SessionBridgeFinish
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.OriginsSlots
import all TlsAuthentication.Targets.Transcript
import all tls.Wire.Presentation
import all tls.Wire
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Records.Output
import all tls.Records.Keys
import all tls.KeySchedule

/-!
# Factoring the actual service transition before the traffic key

The signing function is only applied to the service's selected handle,
scheme and original signing input. No server receive call is used to
rebuild the source. The reconstruction is exact on every emitting step.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open Spec.Tlsext.Presentation Service Channel Oracle SessionBridge

variable {S : Type} {plan : ServicePlan S} {srv : Server S} {st next : S}
  {id i : Nat} {slot : Slot} {d : Draft} {offer : ClientHello} {hello : Incoming}
  {s : Suite} {shared coins packet output reply : Bytes} {h : History}
  {peer : ServerSend}

attribute [local irreducible] Service.sealRecords Channel.serverExchange
  Source.finished

/-- Supply the slot buffer with the new input already appended. Failure
branches need not emit anything. On a successful branch the builder gets
only the public offer, share, random, preselected slot and signing answer. -/
@[expose] public def build (plan : ServicePlan S) (p : PublicInput) (id : Nat) (slot : Slot)
    (tape : Bytes) (sign : Key → SignatureScheme → Bytes → Option Bytes) :
    Option (Suite × Source) := do
  let .issue d := plan.choose p id slot | none
  let offer ← clientHelloMessage (Wire.bytes d.offer)
  let client ← (offeredShares offer).find? (fun k => k.group == d.group)
  let (share,_) ← serverExchange d.group client.key_exchange.items
    ((tape.drop 32).take (serverWidth d.group))
  let hello := plan.hello p slot d (tape.take 32) share
  let sh ← serverHelloOf (Wire.bytes hello.toHandshake)
  let s ← cipherSuiteOf? sh.cipher_suite
  let output ← sign d.key d.algorithm (signingInput slot d hello s)
  return (s,prepare slot d hello output)

/-- Original service arguments, stopped immediately after signing. -/
@[expose] public def fromStep (srv : Server S) (plan : ServicePlan S)
    (st : S) (i : Nat) (packet : Bytes) : Option (Suite × Source) :=
  let slot := {plan.slot st i with pending := (plan.slot st i).pending ++ packet}
  build plan (plan.profile st) i slot (srv.ephemeral st i)
    (fun k alg msg => (srv.credential st k).bind fun sk =>
      srv.sign sk alg msg (plan.signCoins st i))

@[expose] public def macKey (k : Secret) : Bytes := finishKey k.suite k.secret

/-- For an actual session the two outputs together are precisely the
original server-handshake expansion. -/
public theorem expand_server (sess : Session) :
    expanded sess.suite (handshakeSecret sess.suite (earlySecret sess.suite
      (zeroString sess.suite)) sess.sharedSecret) 1 sess.helloTranscript =
      material sess.serverHandshakeSecret ++ macKey sess.serverHandshakeSecret := by
  unfold Session.serverHandshakeSecret
  rfl

public theorem emit_source
    (emit : Emit srv st i slot d offer hello s shared coins output reply h)
    (member : Targets.Entry.finish id peer ∈ h) :
    let src := prepare slot d hello output
    let k := peer.beforeFinished.serverHandshakeSecret
    id = i ∧ peer.beforeFinished.suite = s ∧
    peer.beforeFinished.helloTranscript = src.hellos s ∧
    peer.beforeFinished.transcript = src.transcript s ∧
    Wire.bytes peer.finished = src.finished s (macKey k) ∧
    (src.fragments s (macKey k)).length ≤ maxSeals ∧
    ∃ raw, reply = clear hello.toHandshake ++ raw ∧
      sealRecords k 0 (src.parts s (macKey k)) = some raw := by
  obtain ⟨cv,sig,fin,raw,v,_,_,_,out,small,alg,enc,_,_,mac,size,made,eq,log⟩ := emit
  rw [log] at member
  simp at member
  obtain ⟨rfl,rfl⟩ := member
  let src := prepare slot d hello output
  let b := flight slot d hello sig fin
  let sess : Session := {
    offer, suite := s, sharedSecret := shared
    helloTranscript := b.helloBytes s
    serverMessages := (messages b).dropLast.flatten }
  have start : sess.helloTranscript = src.hellos s :=
    (prepare_hellos slot d hello sig fin output s).symm
  have sigTag : sig.msg_type = HandshakeType.certificate_verify := v.2.2.2.2.2.2.1
  have finTag : fin.msg_type = HandshakeType.finished := v.2.2.2.2.2.2.2.1
  have prior : src.headers = (messages b).dropLast :=
    prepare_headers small out alg enc sigTag
  have transcript : sess.transcript = src.transcript s := by
    rw [Session.transcript,start,Source.transcript,prior]
  let key := macKey sess.serverHandshakeSecret
  have last : Wire.bytes fin.toHandshake = src.finished s key := by
    change Wire.frame fin.msg_type fin.body.items = _
    rw [finTag,mac,Source.finished,← transcript]
    have check := expected_check sess
    unfold FinishedCheck at check
    exact congrArg (Wire.frame HandshakeType.finished) check
  have full : src.fragments s key = (messages b).flatMap Spec.TlsConn.fragments := by
    rw [Source.fragments,prior,← last]
    simp only [b,flight,messages]
    cases d.request <;> rfl
  have fits : (src.fragments s key).length ≤ maxSeals := by rw [full]; exact size
  refine ⟨rfl,rfl,start,transcript,last,fits,raw,eq,?_⟩
  change sealRecords sess.serverHandshakeSecret 0 (src.parts s key) = some raw
  rw [Source.no_clipping fits,full]
  exact made

/-- The executable precomputation succeeds on every reference transition
that actually emits a Finished. The result identifies the exact plaintext
issued by this transition, without consulting its history or reply. -/
public theorem step_source
    (step : plan.Step srv st i packet next reply h)
    (member : Targets.Entry.finish id peer ∈ h) :
    let suite := peer.beforeFinished.suite
    let k := peer.beforeFinished.serverHandshakeSecret
    id = i ∧ i < plan.slots ∧ (plan.slot st i).consumed = false ∧
    (plan.slot next i).consumed = true ∧
    ∃ src raw, fromStep srv plan st i packet = some (suite,src) ∧
      peer.beforeFinished.helloTranscript = src.hellos suite ∧
      peer.beforeFinished.transcript = src.transcript suite ∧
      Wire.bytes peer.finished = src.finished suite (macKey k) ∧
      (src.fragments suite (macKey k)).length ≤ maxSeals ∧
      ClearRecords (clear src.hello.toHandshake) (Wire.bytes src.hello.toHandshake) ∧
      reply = clear src.hello.toHandshake ++ raw ∧
      sealRecords k 0 (src.parts suite (macKey k)) = some raw := by
  unfold ServicePlan.Step at step
  split at step
  · rename_i active
    obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1] at member; contradiction
    · rw [action.2.1] at member; contradiction
    · rw [action.2.2.1] at member; contradiction
    rename_i draft chosen
    obtain ⟨spent,_,_,offer,client,selection,exchange⟩ := action
    split at exchange
    · rw [exchange.2] at member; contradiction
    rename_i share shared ex
    split at exchange
    · rw [exchange.2] at member; contradiction
    obtain ⟨suite,neg,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2] at member; contradiction
    rename_i output signing
    obtain ⟨cap,_,sh,_,hello,_,_,_,_,_,_,_,_,pick,_⟩ := neg
    obtain ⟨_,offerEq,_,_,_,_,clientEq,_⟩ := selection
    obtain ⟨eq,suiteEq,start,transcript,last,size,raw,head,made⟩ := emit_source signed member
    dsimp only
    rw [suiteEq]
    refine ⟨eq,active.1,active.2,by rw [spent],_,raw,?_,start,transcript,last,size,Origins.clear_record _ cap,head,made⟩
    unfold fromStep build
    simp only [chosen,offerEq,Option.bind_eq_bind,Option.bind_some,clientEq,ex,hello,pick,signing]
    rfl
  · rw [step.2.2] at member; contradiction

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
