module

public import TlsAuthentication.Foundations.SessionGeneralFinish
import all TlsAuthentication.Handshake
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle
import all tls.Messages.Session
import all tls.KeySchedule

/-!
# Pointwise session disagreement for arbitrary real executions

The hypotheses of the case analysis are just an honest adaptive service,
a captured execution, and the existing residual event. In the final case,
the only tag query needs the logged service digest. This identifies the
verification equation on the actual derived key. A computational reduction
must still simulate the execution and account for resources and key changes.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tls13 Recorder
open SessionBridge Channel

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing}

@[expose] public def actualKey (s : Session) : Bytes :=
  finishKey s.serverHandshakeSecret.suite s.serverHandshakeSecret.secret

public structure ChangedFinished (w : Flight) (peer : ServerSend) : Prop where
  secret : peer.beforeFinished.serverHandshakeSecret = w.signedSession.serverHandshakeSecret
  different : transcriptHash peer.beforeFinished.suite w.signedSession.transcript ≠
    transcriptHash peer.beforeFinished.suite peer.beforeFinished.transcript
  checked : FinishedCheck peer.beforeFinished.suite (actualKey peer.beforeFinished)
    w.signedSession.transcript w.finished.body.items

/-- Under the real traffic key, the logged service digest is distinct from
the digest of the actual accepted flight. No key distribution is presumed. -/
public theorem ChangedFinished.win {q : Resources} {p : Oracle.Player}
    (changed : ChangedFinished w peer)
    (eligible : Oracle.Eligible (q.limits 1) p)
    (query : ∀ u ∈ p.queries, (Oracle.eval u []).left =
      transcriptHash peer.beforeFinished.suite peer.beforeFinished.transcript)
    (output : let out := (Oracle.run p []
        (tagStep peer.beforeFinished.suite (actualKey peer.beforeFinished)) []).2
      out.left = transcriptHash peer.beforeFinished.suite w.signedSession.transcript ∧
        out.right = w.finished.body.items) :
    tagForgery peer.beforeFinished.suite p (actualKey peer.beforeFinished) := by
  refine finish_event (q := q) eligible ⟨_,_,changed.checked,output.1,output.2,?_⟩
  intro u mem
  rw [query u mem]
  exact changed.different.symm

/-- Classify every concrete witness of the original divergence event.
The three digest alternatives supply distinct inputs with a common digest
and the client challenge in its prescribed location. -/
public theorem session_cases (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (different : Divergence (g.publicInput ω) (g.log a ω v) last b w) :
    ∃ op peer c, Signed (g.log a ω v) op peer c ∧ op.key = w.key ∧
      (DigestHit b (b.throughCertificate w.before.suite) (c.throughCertificate peer.beforeFinished.suite) ∨
       (b.retry ≠ none ∧ c.retry ≠ none ∧
          DigestHit b (Wire.bytes b.clientHello) (Wire.bytes c.clientHello)) ∨
       (CommonMessages b c ∧ peer.name = (g.publicInput ω).cfg.host ∧
        peer.beforeFinished.offer = w.signedSession.offer ∧
        peer.beforeFinished.suite = w.before.suite ∧
        (peer.beforeFinished.sharedSecret ≠ w.signedSession.sharedSecret ∨
          (peer.beforeFinished.sharedSecret = w.signedSession.sharedSecret ∧
           b.signature.toHandshake ≠ c.signature.toHandshake ∧
           (DigestHit b w.signedSession.transcript peer.beforeFinished.transcript ∨
              ChangedFinished w peer))))) := by
  obtain ⟨op,peer,c,signed,key,cases⟩ := divergence_cases honest cap different
  refine ⟨op,peer,c,signed,key,?_⟩
  rcases cases with hit | retry | ⟨common,broken⟩
  · exact .inl hit
  · exact .inr (.inl retry)
  have name := common.service_name honest cap signed
  obtain ⟨offer,suite⟩ := common.negotiation honest cap signed
  refine .inr (.inr ⟨common,name,offer,suite,?_⟩)
  by_cases shared : peer.beforeFinished.sharedSecret = w.signedSession.sharedSecret
  · have sig : b.signature.toHandshake ≠ c.signature.toHandshake :=
      fun eq => broken ⟨common.with_signature eq,name,offer,suite,shared⟩
    refine .inr ⟨shared,sig,?_⟩
    by_cases eq : transcriptHash w.before.suite w.signedSession.transcript =
        transcriptHash peer.beforeFinished.suite peer.beforeFinished.transcript
    · exact .inl (finished_digest_hit honest cap different.1 signed
        (common.transcripts_ne different.1 signed suite sig) eq)
    · have secret := common.secret different.1 signed suite shared
      refine .inr ⟨secret,?_,?_⟩
      · intro bad
        apply eq
        rw [suite] at bad ⊢
        exact bad
      · have sameKey : actualKey peer.beforeFinished = actualKey w.signedSession :=
          congrArg (fun k : Secret => finishKey k.suite k.secret) secret
        rw [sameKey,suite]
        exact checked_finished cap.2.2.2.2.2.2.1
  · exact .inl shared

end TlsAuthentication.Foundations.Origins
