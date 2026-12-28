module

public import TlsAuthentication.Foundations.SessionGeneralName
public import TlsAuthentication.Foundations.SessionBridgeFinish
import all TlsAuthentication.Foundations.SessionGeneralSplit
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.AlignOmission
import all TlsAuthentication.Handshake
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire

/-!
# The remaining digest cut and Finished verification

If key exchange agreed and the signed messages up to Certificate coincide,
the Finished key agrees too. A difference in CertificateVerify therefore
yields either another challenged transcript digest equality or a verified
Finished on a different digest under the service's actual key.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tls13 Recorder

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing}

public theorem CommonMessages.hellos (same : CommonMessages b c) (s : Suite) :
    b.helloBytes s = c.helloBytes s := by
  have retry := same.retry
  cases hb : b.retry <;> cases hc : c.retry <;> simp [hb,hc] at retry
  · simp [Wire.helloBytes,hb,hc,same.first,same.server]
  · simp [Wire.helloBytes,hb,hc,same.first,same.server,retry.1,retry.2]

public theorem CommonMessages.through (same : CommonMessages b c) (s : Suite) :
    b.throughCertificate s = c.throughCertificate s := by
  have request : (b.request.toList.flatMap fun m => Wire.bytes m.toHandshake) =
      (c.request.toList.flatMap fun m => Wire.bytes m.toHandshake) := by
    have req := same.request
    cases r : b.request <;> cases r' : c.request <;> simp [r,r'] at req
    · rfl
    · simp [req]
  simp only [Wire.throughCertificate,Wire.beforeCertificate,same.hellos s,
    same.extensions,request,same.certificate]

public theorem CommonMessages.secret {h : History} (same : CommonMessages b c)
    (bound : b.Binds w) (signed : Signed h op peer c)
    (suite : peer.beforeFinished.suite = w.before.suite)
    (shared : peer.beforeFinished.sharedSecret = w.signedSession.sharedSecret) :
    peer.beforeFinished.serverHandshakeSecret = w.signedSession.serverHandshakeSecret := by
  have hello : peer.beforeFinished.helloTranscript = w.signedSession.helloTranscript := by
    rw [signed.issued.2.2.2.1,suite,← same.hellos]
    exact bound.2.2.2.2.1.symm
  have suites : peer.beforeFinished.suite = w.signedSession.suite := suite
  let traffic := fun (s : Suite) (key tr : Bytes) =>
    Secret.mk s (serverHandshakeTrafficSecret s (handshakeSecret s
      (earlySecret s (zeroString s)) key) tr)
  exact congrArg (fun x : Suite × Bytes × Bytes => traffic x.1 x.2.1 x.2.2)
    (show (peer.beforeFinished.suite,peer.beforeFinished.sharedSecret,peer.beforeFinished.helloTranscript) =
      (w.signedSession.suite,w.signedSession.sharedSecret,w.signedSession.helloTranscript)
       by rw [suites,shared,hello])

public theorem CommonMessages.transcripts_ne {h : History} (same : CommonMessages b c)
    (bound : b.Binds w) (signed : Signed h op peer c)
    (suite : peer.beforeFinished.suite = w.before.suite)
    (diff : b.signature.toHandshake ≠ c.signature.toHandshake) :
    w.signedSession.transcript ≠ peer.beforeFinished.transcript := by
  rw [bound.2.2.2.2.2.2.2.2.1,signed.issued.2.2.2.2.1,suite]
  unfold Wire.throughSignature
  rw [same.through]
  intro eq
  have e := List.append_cancel_left eq
  exact diff (split_message (a := b.signature.toHandshake) (b := c.signature.toHandshake)
    (x := []) (y := []) (by rw [e])).1

private theorem hasRandom_append {nonce left : Bytes}
    (h : TranscriptHash.HasRandom nonce left) (len : nonce.length = 32) (right : Bytes) :
    TranscriptHash.HasRandom nonce (left ++ right) := by
  have n := congrArg List.length h.2
  rw [List.length_take,List.length_drop] at n
  refine ⟨?_,?_⟩
  · cases left with
    | nil => simp at n; omega
    | cons _ _ => exact h.1
  · rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length]
    · exact h.2
    · rw [List.length_drop]; omega

public theorem finished_digest_hit (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w) (bound : b.Binds w)
    (signed : Signed (g.log a ω v) op peer c)
    (ne : w.signedSession.transcript ≠ peer.beforeFinished.transcript)
    (eq : transcriptHash w.before.suite w.signedSession.transcript =
      transcriptHash peer.beforeFinished.suite peer.beforeFinished.transcript) :
    DigestHit b w.signedSession.transcript peer.beforeFinished.transcript := by
  obtain ⟨s,mem,left,_,same⟩ := common_digest (captured_digest cap)
    (issued_suite honest a ω v signed.issued) eq
  refine ⟨s,mem,ne,same,?_⟩
  rw [bound.2.2.2.2.2.2.2.2.1,Wire.throughSignature]
  rcases contains_nonce bound.1 cap.2.2.2.2.2.2.1 left with direct | ⟨first,retry⟩
  · exact .inl (hasRandom_append direct (firstRandom_length cap) _)
  · exact .inr ⟨first,retry.trans (List.prefix_append _ _)⟩

end TlsAuthentication.Foundations.Origins
