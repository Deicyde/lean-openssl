module

public import TlsAuthentication.Foundations.SessionCutRecords
public import TlsAuthentication.Foundations.SessionGeneralExchange
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.SessionGeneralFinish
import all TlsAuthentication.Foundations.OriginsSession
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Peer
import all tls.Messages.Session
import all tls.Wire

/-!
# Separating CertificateVerify at the record layer

Once the shared secret and the signed prefix match, exact replays cannot
alter the next framed handshake message. This uses no uniqueness property
of a signature scheme and no injectivity of a Finished tag or digest.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing} {h : History}

/-- A plaintext prefix through the complete client flight already pins
the exact CertificateVerify, even if the second stream is longer. -/
public theorem same_signature (same : CommonMessages b c)
    (front : b.encryptedFlight <+: c.encryptedFlight) :
    b.signature.toHandshake = c.signature.toHandshake := by
  have request : (b.request.toList.flatMap fun m => Wire.bytes m.toHandshake) =
      (c.request.toList.flatMap fun m => Wire.bytes m.toHandshake) := by
    have req := same.request
    cases r : b.request <;> cases r' : c.request <;> simp [r,r'] at req
    · rfl
    · simp [req]
  obtain ⟨rest,cut⟩ := front
  simp only [Wire.encryptedFlight,same.extensions,request,same.certificate,List.append_assoc] at cut
  have eq := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left cut))
  exact (split_message eq).1

/-- The actual bytes supplied by the memory BIO. -/
@[expose] public def fed (v : Observation) : Bytes :=
  v.log.flatMap fun pair => match pair.1 with
    | .bioWrite bs => bs
    | _ => []

/-- The client packet ledger is anchored at the consumed BIO prefix.
The server ledger is witnessed in the same service history. -/
public structure NewRecord (v : Observation) (last : State) (h : History) (id : Nat)
    (b c : Wire) (peer : ServerSend) : Prop where
  same : CommonMessages b c
  changed : b.signature.toHandshake ≠ c.signature.toHandshake
  service : ∃ pre after reply clear raw rest sent,
    h = pre ++ [.finish id peer, .output id reply] ++ after ∧
    reply = clear ++ raw ++ rest ∧ Framed raw sent ∧
    Opens peer.beforeFinished.serverHandshakeSecret 0 sent c.encryptedFlight
  client : ∃ clear raw received,
    fed v = clear ++ raw ++ last.transport.input ∧
    ClearRecords clear b.inboundClear ∧ Framed raw received ∧
    Opens peer.beforeFinished.serverHandshakeSecret 0 received b.encryptedFlight ∧
    ∀ sent, Opens peer.beforeFinished.serverHandshakeSecret 0 sent c.encryptedFlight →
      FreshPacket peer.beforeFinished.serverHandshakeSecret 0 received sent

public theorem changed_record (same : CommonMessages b c) (bio : b.FromBIO v last w)
    (bound : b.Binds w) (signed : Signed h op peer c)
    (suite : peer.beforeFinished.suite = w.before.suite)
    (shared : peer.beforeFinished.sharedSecret = w.signedSession.sharedSecret)
    (different : b.signature.toHandshake ≠ c.signature.toHandshake) :
    NewRecord v last h op.sid b c peer := by
  have secret : peer.beforeFinished.serverHandshakeSecret = w.before.serverHandshakeSecret :=
    same.secret bound signed suite shared
  refine ⟨same,different,?_,?_⟩
  · obtain ⟨_,_,_,_,_,pre,between,after,sign,_,reply,history,_,_,_,_,_,_,_,_,
      clear,raw,rest,out,_,opened⟩ := signed.issued
    obtain ⟨sent,framed,log⟩ := packets opened
    exact ⟨pre ++ [.sign sign] ++ between,after,reply,clear,raw,rest,sent,history,out,framed,log⟩
  · obtain ⟨clear,raw,_,_,consumed,head,opened,_⟩ := bio
    rw [← secret] at opened
    obtain ⟨received,framed,log⟩ := packets opened
    refine ⟨clear,raw,received,consumed,head,framed,log,?_⟩
    intro sent server
    exact (first_opening log server).resolve_left (fun front => different (same_signature same front))

/-- The only digest cuts are now the signed prefix and the optional
first ClientHello on retry. There is no Finished-digest alternative. -/
@[expose] public def PrefixHit (b : Wire) (w : Flight) (peer : ServerSend) (c : Wire) :=
  DigestHit b (b.throughCertificate w.before.suite) (c.throughCertificate peer.beforeFinished.suite) ∨
    (b.retry ≠ none ∧ c.retry ≠ none ∧
      DigestHit b (Wire.bytes b.clientHello) (Wire.bytes c.clientHello))

public theorem classify (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w) (bio : b.FromBIO v last w)
    (diff : Divergence (g.publicInput ω) (g.log a ω v) last b w) :
    ∃ op peer c, Signed (g.log a ω v) op peer c ∧ op.key = w.key ∧ op.sid < plan.slots ∧
      (PrefixHit b w peer c ∨ ExchangeFailed t (g.server.ephemeral (g.initial ω) op.sid) ∨
        NewRecord v last (g.log a ω v) op.sid b c peer) := by
  obtain ⟨op,peer,c,signed,key,cases⟩ := session_cases honest cap diff
  refine ⟨op,peer,c,signed,key,(issued_random honest a ω v signed.issued).1,?_⟩
  rcases cases with digest | retry | ⟨common,_,_,suite,exchange | ⟨shared,sig,_⟩⟩
  · exact .inl (.inl digest)
  · exact .inl (.inr retry)
  · exact .inr (.inl (common.exchange_failed honest cap signed exchange))
  · exact .inr (.inr (changed_record common bio diff.1 signed suite shared sig))

end TlsAuthentication.Foundations.Origins.SessionCut
