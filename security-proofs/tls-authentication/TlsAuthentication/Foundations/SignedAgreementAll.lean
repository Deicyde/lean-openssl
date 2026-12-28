module

public import TlsAuthentication.Foundations.SignedAgreementTransfer
public import TlsAuthentication.Foundations.SignatureCells
import all TlsAuthentication.Foundations.SignedAgreement
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Handshake
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Messages.Session
import all tls.Connection.State
import all tls.Wire
import all tls.Wire.Presentation
import all Spec

/-!
# Agreement on the client's actual bytes even if the binding check fails

The client's own transcript can omit the final ServerHello. Its inclusion
bit is determined by the recovered message, so two captures still agree on
what the client signed. This also handles the larger domain used by the
signature reduction, where binding is not required.
-/

namespace TlsAuthentication
namespace Targets
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations.Origins

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}

public theorem Captured.agree_all_messages (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w')
    (secret : w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret) :
    CommonMessages b b' ∧ b.signature.toHandshake = b'.signature.toHandshake ∧
      b.finished.toHandshake = b'.finished.toHandshake := by
  obtain ⟨_,_,eq⟩ := aligned bio bio' secret
  have valid := Recorder.valid_wire h.2.2.2.2.1 h.2.2.2.2.2.1
  have valid' := Recorder.valid_wire h'.2.2.2.2.1 h'.2.2.2.2.2.1
  obtain ⟨exts,req,cert,sig,fin⟩ := protected_messages valid valid' eq
  exact ⟨⟨h.agree_offer h' bio bio',h.agree_retry h' bio bio',
    h.agree_server_hello h' bio bio',exts,req,cert⟩,sig,fin⟩

private def actualThrough (b : Wire) (s : Spec.Tls13.Suite) : Bytes :=
  (Recorder.offeredBytes b s ++ (if b.sentinel then [] else Wire.bytes b.serverHello.toHandshake)) ++
    (Wire.bytes b.extensions.toHandshake ++
      b.request.toList.flatMap (fun req => Wire.bytes req.toHandshake)) ++
    Wire.bytes b.certificate.toHandshake

private theorem Captured.through (h : Captured r addr x v last t b w) :
    w.certified.transcript = actualThrough b w.before.suite := by
  obtain ⟨_,_,_,_,wire,run,body,_⟩ := h
  have cert := (Recorder.same_messages wire body).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := body
  obtain ⟨hello,msgs,_⟩ := Recorder.negotiated_bytes (Recorder.valid_wire wire run) neg
  rw [w.transcripts.1,cert,Witness.Site.Direct.encoded]
  change (w.before.helloTranscript ++ w.before.serverMessages) ++ _ = _
  rw [hello,msgs]
  rfl

private theorem actual_eq (common : CommonMessages b b') (s : Spec.Tls13.Suite) :
    actualThrough b s = actualThrough b' s := by
  have first := common.hellos s
  rw [Recorder.extends_server,Recorder.extends_server,common.server] at first
  have offer := List.append_cancel_right first
  have request : (b.request.toList.flatMap fun m => Wire.bytes m.toHandshake) =
      (b'.request.toList.flatMap fun m => Wire.bytes m.toHandshake) := by
    have req := common.request
    cases r : b.request <;> cases r' : b'.request <;> simp [r,r'] at req
    · rfl
    · simp [req]
  have flag : b.sentinel = b'.sentinel := by
    rw [Wire.sentinel,Wire.sentinel,common.server]
  rw [actualThrough,actualThrough,flag,offer,common.server,common.extensions,request,
    common.certificate]

public theorem Captured.agree_all_signedBytes (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w')
    (secret : w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret) :
    Experiment.signedBytes w = Experiment.signedBytes w' := by
  have common := (h.agree_all_messages h' bio bio' secret).1
  have suite : w.before.suite = w'.before.suite := congrArg Secret.suite secret
  have certified : w.certified.suite = w'.certified.suite := suite
  rw [Experiment.signedBytes,Experiment.signedBytes,h.through,h'.through,
    suite,certified,actual_eq common]

end Targets

namespace Foundations.Signatures
open Targets Targets.Recorder Experiment Composition Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {r r' : Recorder} {q : Resources}
  {a : d.Attacker} {ω : Ω}

private theorem include_required (agree : SecretAgreement) (frame : FramingSafe d)
    (rec : Recording d r) (rec' : Recording d r') (hw : d.law.support ω) :
    Required d r q a ω → Required d r' q a ω := by
  rintro ⟨meter,v,run,ok,fresh,last,t,b,w,cap,allowed,no⟩
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp run).1).mpr ok
  obtain ⟨last',t',b',w',cap'⟩ := rec'.all a ω v sent hw run world
  have bio := rec.records a ω v sent last t b w hw run world cap
  have bio' := rec'.records a ω v sent last' t' b' w' hw run world cap'
  have key := cap.agree_key cap'
  have secret := agree cap cap' bio bio' (frame ω hw)
  have msg := cap.agree_all_signedBytes cap' bio bio' secret
  refine ⟨meter,v,run,ok,fresh,last',t',b',w',cap',?_,fun prior => no ((prior_iff key msg).mpr prior)⟩
  rw [← key]
  exact allowed

public theorem required_independent (agree : SecretAgreement) (frame : FramingSafe d)
    (rec : Recording d r) (rec' : Recording d r') (hw : d.law.support ω) :
    Required d r q a ω ↔ Required d r' q a ω :=
  ⟨include_required agree frame rec rec' hw,include_required agree frame rec' rec hw⟩

end Foundations.Signatures
end TlsAuthentication
