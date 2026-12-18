module
public import TlsAuthentication.Witness.DriverSecond
public import TlsAuthentication.Witness.DriverEvents
public import TlsAuthentication.Witness.DriverTrace
public import TlsAuthentication.Witness.DriverCheck
import all TlsAuthentication.Witness.Flight
import all TlsAuthentication.Witness.ClientRun
import all TlsAuthentication.Witness.ClientFinish
import all tls.Messages.Session
import all tls.Messages.Authentication
import all tls.KeySchedule
import all Spec
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Keys
import all tls.Records.Input
import all tls.Records.Output
import all tls.ClientComp
import all tls.Client
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Random
import all HostComp
import all Partial
import Init.Data.Range.Lemmas

/-!
# Executing the verified trace through both connect calls

The hypotheses describe the literal setup transition, the three draws and
a nonzero X25519 result. All server selection, delivery, message decoding,
continuation, Finished, key and return-value facts are consequences.
-/
namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

open Experiment
attribute [local irreducible] law profile key secret credential Direct.protectedReply
  Direct.initialSession Direct.session Session.serverApplicationSecret Session.clientApplicationSecret
  Session.serverHandshakeSecret Session.clientHandshakeSecret Channel.serverExchange
  Service.sealRecords Spec.Tlsrecord.protect Spec.TlsConn.step Spec.TlsConn.setup
  Handshake.openClient Handshake.connectAt Handshake.exchange Rng.draw

private theorem checked {events : List Event} {c : Session} {t : Client} {der : Bytes}
    {peer : ServerSend} (same : c = peer.beforeFinished.record peer.finished)
    (eventsOk : Handshake.Messages der events) (done : Complete events c t) :
    Handshake.Checked der peer t := by
  obtain ⟨stage,complete,empty,width,reports,read,write⟩ := done
  refine ⟨stage,complete,empty,width,reports.symm ▸ eventsOk,?_,?_⟩
  · rw [read, same]; rfl
  · rw [write, same]; rfl

private theorem logged {issue : Issuer} {ω : Tape} {g : Rng} {r : Receiver} {bs ys : Bytes}
    {op : Signing} {peer : ServerSend}
    (sent : ((server issue (Direct.responder Example.front)).receive (initial ω.1) 0
      (Framing.handshakeRecord 0x0301 bs)).2 = (ys,[.sign op,.finish 0 peer])) :
    ∃ next, Handshake.exchange issue Example.front ω (mid (profile issue ω.1.1).cfg g r bs) =
      (next,ys,[.sign op,.finish 0 peer]) := by
  unfold Handshake.exchange
  exact ⟨_, congrArg (Prod.mk _) sent⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- A sufficient local condition for arbitrary draw values. It refers to
setup, DRBG transitions, and a single X25519 result. No execution of the
client beyond setup and no server reply is assumed. -/
public theorem executes (derive : Issuance.Derive) (ω : Tape) (hw : law.support ω)
    (fresh : ¬ Reserved ω) (random sid a b : Vector UInt8 32)
    (g₀ g₁ g₂ g₃ : Rng)
    (setupOk : Handshake.openClient (Example.issuer derive) ω =
      (.done {cfg := (profile (Example.issuer derive) ω.1.1).cfg, rng := g₀},48))
    (randomOk : (g₀.draw env .publicDrbg 32).run = .pure (some (random.toList,g₁)))
    (sidOk : (g₁.draw env .publicDrbg 32).run = .pure (some (sid.toList,g₂)))
    (keyOk : (g₂.draw env .privateDrbg 32).run = .pure (some (a.toList,g₃)))
    (coins : (ω.1.2.drop 32).take 32 = b.toList)
    (nz : Spec.X25519.isAllZero (Spec.X25519.sharedSecret b (Spec.X25519.publicKey a)) = false) :
    Handshake.Accepted (Example.issuer derive) Example.front ω := by
  let issue := Example.issuer derive
  let cfg := (profile issue ω.1.1).cfg
  obtain ⟨client,bs,built,len,sent⟩ :=
    Example.offer_sent derive ω hw fresh random sid a b coins nz
  obtain ⟨width,_,d,offer,peer,share,shared,cv,_,bsEq,parsed,_,reply,run,alg,sigLen,
    negotiated,tag,ends,helloLen,extLen,certLen⟩ :=
    Example.driver_trace derive ω hw fresh built sent
  let slot : Service.Slot := {pending := Framing.handshakeRecord 0x0301 bs}
  let hello := Example.front.hello slot d (ω.1.2.take 32) share
  let msg := Direct.cvMessage cv
  let before := Direct.session offer shared (Service.flight slot d hello msg msg)
  let fin := Direct.finishMessage before
  let complete := before.record fin
  let read := (Direct.initialSession d offer hello shared).serverHandshakeSecret
  let tail := remaining read d.extensions d.certificate msg fin complete
  have path : Runs (handshake cfg)
      (.action (.draw .publicDrbg 32) random.toList :: .action (.draw .publicDrbg 32) sid.toList ::
       .action (.draw .privateDrbg 32) a.toList :: .action (.send [Codec.encode d.offer]) () ::
       .incoming hello :: tail) () [] := run
  rw [← bsEq] at path
  obtain ⟨r,expect,first⟩ := first_wait (rest := tail) path randomOk sidOk keyOk
  have connected₁ : Handshake.connectAt ω 1 {cfg,rng := g₀} = (.done (mid cfg g₃ r bs,.ret (-1)),0) :=
    connect_result ω 1 (.inl rfl) first
  have nonempty : (Direct.protectedReply slot d offer hello shared cv).1 ≠ [] := by
    rw [← reply]; exact sent
  obtain ⟨w,x,y,z,op,records,opSid,p₁,p₂,p₃,p₄⟩ := packets parsed.shape sigLen nonempty
  let ys := Service.clear hello.toHandshake ++ (w ++ (x ++ (y ++ (z ++ []))))
  have exactReply := reply.trans records
  have ysLen : ys.length = 616 := (congrArg (fun p : Bytes × History => p.1.length) exactReply).symm.trans width
  have firstOk : Fits hello := fits ends (List.mem_cons.mpr (.inl (Prod.ext tag helloLen)))
  have eeOk : Fits d.extensions := by
    apply fits parsed.shape.endExt
    rw [parsed.shape.extensions,extLen]
    decide +kernel
  have certOk : Fits d.certificate := by
    apply fits parsed.shape.endCert
    rw [parsed.shape.certificate,certLen]
    decide +kernel
  have sigOk : Fits msg := by
    apply fits rfl
    rw [show msg.msg_type = HandshakeType.certificate_verify by rfl,cv_length sigLen]
    decide +kernel
  have suite : before.suite = Direct.suite := by unfold before Direct.session; rfl
  have finishOk : Fits fin := by
    apply fits rfl
    rw [show fin.msg_type = HandshakeType.finished by rfl,finish_length suite]
    decide +kernel
  have suite' : complete.suite = Direct.suite := by unfold complete Session.record; exact suite
  have follows := five_records (cfg := cfg) (g := g₃) complete suite' expect tag
    firstOk eeOk certOk sigOk finishOk p₁ p₂ p₃ p₄
  obtain ⟨last,connected₂,done⟩ := second_connect ω bs ysLen follows
  obtain ⟨next,emitted⟩ := logged (ω := ω) (g := g₃) (r := r) (bs := bs) exactReply
  have events := event_messages ((support ω).mp hw).1.1 parsed negotiated alg before
  exact ⟨_,_,_,_,_,_,_,setupOk,connected₁,record_size 0x0301 len,emitted,opSid,ysLen,connected₂,
    checked rfl events done⟩

end TlsAuthentication.Witness.Site.Driver
