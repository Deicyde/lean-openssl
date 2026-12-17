module

public import TlsAuthentication.Experiment
public import TlsAuthentication.Handshake
import all tls.Messages.Session
import all tls.Wire
import all tls.Wire.Presentation

/-! # Agreement from the inputs to the TLS key schedule -/

namespace TlsAuthentication.Experiment
open Spec.TlsConn Spec.Tlsext

/-- The server send and the checked client flight agree on the inputs before Finished.
The hello transcript is retained separately because it enters key derivation on its own. -/
@[expose] public def Aligned (w : Flight) (peer : ServerSend) : Prop :=
  peer.beforeFinished.suite = w.signedSession.suite ∧
  peer.beforeFinished.sharedSecret = w.signedSession.sharedSecret ∧
  peer.beforeFinished.helloTranscript = w.signedSession.helloTranscript ∧
  peer.beforeFinished.transcript = w.signedSession.transcript

/-- The server send contains the Finished computed from the server's own session. -/
@[expose] public def ValidFinished (peer : ServerSend) : Prop :=
  peer.finished.msg_type = HandshakeType.finished ∧
  peer.finished.body.items = expectedFinished peer.beforeFinished

private theorem schedule_agreement {s t : Session} (suite : s.suite = t.suite)
    (secret : s.sharedSecret = t.sharedSecret) (hellos : s.helloTranscript = t.helloTranscript)
    (tr : s.transcript = t.transcript) :
    expectedFinished s = expectedFinished t ∧
    ∀ m : Handshake,
      (s.record m).serverApplicationSecret = (t.record m).serverApplicationSecret ∧
      (s.record m).clientApplicationSecret = (t.record m).clientApplicationSecret := by
  unfold Session.transcript at tr
  rw [hellos] at tr
  have msgs := List.append_cancel_left tr
  cases s
  cases t
  cases suite
  cases secret
  cases hellos
  cases msgs
  exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem handshake_eq {x y : Handshake} (tag : x.msg_type = y.msg_type)
    (body : x.body.items = y.body.items) : x = y := by
  have hb := Vec.ext body
  cases x
  cases y
  cases tag
  cases hb
  rfl

/-- Alignment implies byte-for-byte agreement on Finished and both subsequent application
secrets. The existence and authorization of an aligned server send are separate obligations. -/
public theorem Aligned.agree {w : Flight} {cfg : Config} {t : Trace} {peer : ServerSend}
    (a : Aligned w peer) (c : w.Checked cfg t) (f : ValidFinished peer) :
    peer.finished = w.finished.toHandshake ∧
    (peer.beforeFinished.record peer.finished).serverApplicationSecret =
      w.completed.serverApplicationSecret ∧
    (peer.beforeFinished.record peer.finished).clientApplicationSecret =
      w.completed.clientApplicationSecret := by
  obtain ⟨suite, secret, hellos, tr⟩ := a
  obtain ⟨mac, keys⟩ := schedule_agreement suite secret hellos tr
  obtain ⟨_, _, tag, _, body, _⟩ := c
  have eq : peer.finished = w.finished.toHandshake :=
    handshake_eq (f.1.trans tag.symm) (f.2.trans (mac.trans body.symm))
  refine ⟨eq, ?_⟩
  rw [eq]
  exact keys w.finished.toHandshake

end TlsAuthentication.Experiment
