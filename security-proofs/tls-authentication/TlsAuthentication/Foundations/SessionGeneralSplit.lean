module

public import TlsAuthentication.Foundations.SessionGeneralCut
import all TlsAuthentication.Foundations.AlignOmission
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.CaptureBinding
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire

/-!
# The two hash cases in an actual session disagreement

Each case identifies the exact distinct messages and their common
digest. There is no hash injectivity assumption. The remaining channel
case keeps the exact client and server messages through Certificate.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tls13 Recorder

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing} {cfg : Config}

@[expose] public def DigestHit (b : Wire) (left right : Bytes) : Prop :=
  ∃ suite ∈ [aes128GcmSha256, aes256GcmSha384],
    left ≠ right ∧ transcriptHash suite left = transcriptHash suite right ∧
    (TranscriptHash.HasRandom (firstRandom b) left ∨
      (TranscriptHash.HasRandom (firstRandom b) (Wire.bytes b.clientHello) ∧
        Wire.frame 254 (transcriptHash suite (Wire.bytes b.clientHello)) <+: left))

public theorem DigestHit.win {left right : Bytes} (hit : DigestHit b left right)
    (p : Oracle.Player)
    (outputs :
      let result := Oracle.run p (Circuit.octets (firstRandom b)) (fun _ m => (m.left,[])) []
      result.1 = Wire.bytes b.clientHello ∧ result.2.left = left ∧ result.2.right = right) :
    TranscriptHash.Win (firstRandom b) p := by
  obtain ⟨hello,l,r⟩ := outputs
  unfold TranscriptHash.Win
  dsimp only
  rw [hello,l,r]
  exact hit

private theorem contains_nonce (vb : b.Valid)
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    {s : Suite} (hash : w.before.suite.hash = s.hash) :
    let left := b.throughCertificate w.before.suite
    TranscriptHash.HasRandom (firstRandom b) left ∨
      (TranscriptHash.HasRandom (firstRandom b) (Wire.bytes b.clientHello) ∧
        Wire.frame 254 (transcriptHash s (Wire.bytes b.clientHello)) <+: left) := by
  obtain ⟨rest,cut⟩ := service_cut b w.before.suite
  dsimp only
  rw [cut,offered_digest b hash]
  cases retry : b.retry with
  | none =>
    left
    simp only [offeredBytes,retry]
    refine ⟨congrArg some vb.1,?_⟩
    have len := first_length body
    rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length]
    · rfl
    · rw [List.length_drop]; omega
  | some _ =>
    right
    refine ⟨⟨congrArg some vb.1,rfl⟩,?_⟩
    simp only [offeredBytes,retry,List.append_assoc]
    exact ⟨_,rfl⟩

/-- The same split applies when replaying a transcript with ideal draws.
Only successful checking, actual framed inputs and the service suite enter. -/
public theorem signed_cut_cases
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    (bound : b.Binds w) (valid : c.Valid) (offered : Channel.Offered peer.beforeFinished.suite)
    (same : c.signedBytes peer.beforeFinished.suite = b.signedBytes w.before.suite) :
    DigestHit b (b.throughCertificate w.before.suite) (c.throughCertificate peer.beforeFinished.suite) ∨
      (b.retry ≠ none ∧ c.retry ≠ none ∧
        DigestHit b (Wire.bytes b.clientHello) (Wire.bytes c.clientHello)) ∨
      CommonMessages b c := by
  have digest : KnownDigest w.before.suite := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := body
    exact negotiated_digest bound.1 neg
  unfold Wire.signedBytes at same
  obtain ⟨suite,mem,left,right,eq⟩ := common_digest digest offered (List.append_cancel_left same).symm
  by_cases cut : b.throughCertificate w.before.suite = c.throughCertificate peer.beforeFinished.suite
  · rcases matching_cut bound.1 valid left right cut with messages | ⟨hr,hc,ne,hash⟩
    · exact .inr (.inr messages)
    · exact .inr (.inl ⟨hr,hc,suite,mem,ne,hash,.inl ⟨congrArg some bound.1.1,rfl⟩⟩)
  · exact .inl ⟨suite,mem,cut,eq,contains_nonce bound.1 body left⟩

/-- A previously signed message on the real execution falls into the
two transcript cases or a disagreement after the common prefix. -/
public theorem divergence_cases (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (different : Divergence (g.publicInput ω) (g.log a ω v) last b w) :
    ∃ op peer c, Signed (g.log a ω v) op peer c ∧ op.key = w.key ∧
      (DigestHit b (b.throughCertificate w.before.suite) (c.throughCertificate peer.beforeFinished.suite) ∨
       (b.retry ≠ none ∧ c.retry ≠ none ∧
          DigestHit b (Wire.bytes b.clientHello) (Wire.bytes c.clientHello)) ∨
       (CommonMessages b c ∧ ¬ Linked (g.publicInput ω) b w peer c)) := by
  obtain ⟨bound,_,op,peer,c,signed,key,same,broken⟩ := different
  have cases := signed_cut_cases cap.2.2.2.2.2.2.1 bound signed.issued.1
    (issued_suite honest a ω v signed.issued) same
  exact ⟨op,peer,c,signed,key,cases.imp_right (fun h => h.imp_right fun eq => ⟨eq,broken⟩)⟩

end TlsAuthentication.Foundations.Origins
