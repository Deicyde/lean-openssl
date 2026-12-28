module

public import TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.OriginsRandom
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Handshake
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.Framing
import all tls.Messages.ClientHello
import all tls.ClientComp
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire

/-!
# An omitted ServerHello versus the actual signed service transcript

This file compares only the messages checked and emitted in the supplied
execution. In particular the first ClientHello may differ, retry may occur
on just one side, and the two negotiated encryption algorithms need not agree.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open Recorder Witness.Site.Direct

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A} {ω : Ω}
  {addr : Vector UInt8 4} {r : Recorder} {x : Sample} {v : Observation}
  {cfg : Config} {last : State} {t : Trace} {b c : Wire} {w : Flight} {peer : ServerSend}

private theorem offered_digest (b : Wire) {s u : Suite} (h : s.hash = u.hash) :
    offeredBytes b s = offeredBytes b u := by
  cases retry : b.retry <;> simp only [offeredBytes, retry, digest_congr h]

/-- Decode the messages before the two cuts. A direct ClientHello cannot
coincide with a synthetic message_hash. With two retries, skip only fixed
width synthetic headers and decode both following messages separately. -/
private theorem after_offer {left right : Bytes} (suite : Suite) (vb : b.Valid) (vc : c.Valid)
    (same : offeredBytes b suite ++ left = offeredBytes c suite ++ right) : left = right := by
  cases hb : b.retry with
  | none =>
    cases hc : c.retry with
    | none =>
      simp only [offeredBytes, hb, hc] at same
      exact (split_message same).2
    | some _ =>
      simp only [offeredBytes, hb, hc, Wire.bytes, Wire.frame, List.cons_append,
        List.cons.injEq, vb.1] at same
      exact False.elim ((by decide : HandshakeType.client_hello ≠ (254 : UInt8)) same.1)
  | some _ =>
    cases hc : c.retry with
    | none =>
      simp only [offeredBytes, hb, hc, Wire.bytes, Wire.frame, List.cons_append,
        List.cons.injEq, vc.1] at same
      exact False.elim ((by decide : (254 : UInt8) ≠ HandshakeType.client_hello) same.1)
    | some _ =>
      simp only [offeredBytes, hb, hc, List.append_assoc] at same
      have tail := suffix_eq same (by simp [Wire.frame, transcriptHash])
      exact (split_message (split_message tail).2).2

private theorem client_cut (vb : b.Valid)
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    (omitted : b.sentinel = true) :
    ∃ rest, w.certified.transcript =
      offeredBytes b w.before.suite ++ (Wire.bytes b.extensions.toHandshake ++ rest) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, neg⟩, _⟩ := body
  obtain ⟨hello, after, _⟩ := negotiated_bytes vb neg
  rw [omitted, ite_eq_left rfl, List.append_nil] at hello
  rw [w.transcripts.1, Session.transcript, hello, after, List.append_assoc, List.append_assoc]
  exact ⟨_, rfl⟩

private theorem service_cut (c : Wire) (suite : Suite) :
    ∃ rest, c.throughCertificate suite =
      offeredBytes c suite ++ (Wire.bytes c.serverHello.toHandshake ++ rest) := by
  rw [Wire.throughCertificate, Wire.beforeCertificate, extends_server]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- Distinct framed inputs follow from the next message tag alone. A retry
cannot compensate for the final ServerHello omitted on the client side. -/
private theorem different (vb : b.Valid)
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    (omitted : b.sentinel = true) (valid : c.Valid) {suite : Suite}
    (hash : suite.hash = w.before.suite.hash) :
    w.certified.transcript ≠ c.throughCertificate suite := by
  obtain ⟨_, before⟩ := client_cut vb body omitted
  obtain ⟨_, service⟩ := service_cut c suite
  rw [before, service, offered_digest c hash]
  intro same
  have eq := (split_message (after_offer _ vb valid same)).1
  have tag := congrArg Handshake.msg_type eq
  rw [vb.2.2.2.1, valid.2.2.1] at tag
  exact (by decide : HandshakeType.encrypted_extensions ≠ HandshakeType.server_hello) tag

public theorem omitted_inputs_differ (cap : Captured r addr x v last t b w)
    (omitted : b.sentinel = true) (valid : c.Valid) {suite : Suite}
    (hash : suite.hash = w.before.suite.hash) :
    w.certified.transcript ≠ c.throughCertificate suite := by
  exact different (valid_wire cap.2.2.2.2.1 cap.2.2.2.2.2.1) cap.2.2.2.2.2.2.1 omitted valid hash

/-- The challenge bytes begin after the handshake header and legacy version. -/
@[expose] public def firstRandom (b : Wire) : Bytes := ((Wire.bytes b.clientHello).drop 6).take 32

private theorem first_length
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs)) :
    38 ≤ (Wire.bytes b.clientHello).length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, ⟨_, _, built, _⟩, _⟩, _⟩ := body
  unfold buildClientHello at built
  obtain ⟨_, _, _, built⟩ := Runs.bind_iff.mp built
  obtain ⟨_, _, _, built⟩ := Runs.bind_iff.mp built
  obtain ⟨_, _, _, built⟩ := Runs.bind_iff.mp built
  obtain ⟨_, _, _, built⟩ := Runs.bind_iff.mp built
  obtain ⟨⟨offer, bytes⟩, _, ok, built⟩ := Runs.bind_iff.mp built
  cases built
  have eq := (Framing.firstOffer_length (Framing.succeeds ok)).2
  omega

public theorem firstRandom_length (cap : Captured r addr x v last t b w) :
    (firstRandom b).length = 32 := by
  have len := first_length cap.2.2.2.2.2.2.1
  rw [firstRandom, List.length_take, List.length_drop]
  omega

private theorem challenged_prefix (vb : b.Valid)
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    (omitted : b.sentinel = true) {suite : Suite} (hash : w.before.suite.hash = suite.hash) :
    TranscriptHash.HasRandom (firstRandom b) w.certified.transcript ∨
      (TranscriptHash.HasRandom (firstRandom b) (Wire.bytes b.clientHello) ∧
        Wire.frame 254 (transcriptHash suite (Wire.bytes b.clientHello)) <+: w.certified.transcript) := by
  have tag := vb.1
  obtain ⟨_, cut⟩ := client_cut vb body omitted
  rw [cut, offered_digest b hash]
  cases retry : b.retry with
  | none =>
    left
    simp only [offeredBytes, retry]
    refine ⟨congrArg some tag, ?_⟩
    have len := first_length body
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    · rfl
    · rw [List.length_drop]; omega
  | some pair =>
    right
    refine ⟨⟨congrArg some tag, rfl⟩, ?_⟩
    simp only [offeredBytes, retry, List.append_assoc]
    exact ⟨_, rfl⟩

private theorem cancel_context
    (same : c.signedBytes peer.beforeFinished.suite = signedBytes w) :
    transcriptHash w.before.suite w.certified.transcript =
      transcriptHash peer.beforeFinished.suite (c.throughCertificate peer.beforeFinished.suite) := by
  unfold Wire.signedBytes at same
  change _ = (List.replicate 64 0x20 ++ "TLS 1.3, server CertificateVerify".toUTF8.toList ++
    [0] ++ transcriptHash w.before.suite w.certified.transcript) at same
  exact (List.append_cancel_left same).symm

/-- This version applies also to a client run using ideal random answers.
It needs no host, implementation, logging, or deployment correspondence. -/
public theorem ideal_digest_inputs {h : History} {id : Nat}
    (run : Runs (handshake cfg) t () []) (wire : b.Records t)
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    (omitted : b.sentinel = true) (issued : Issued h id peer c)
    (offered : Channel.Offered peer.beforeFinished.suite)
    (same : c.signedBytes peer.beforeFinished.suite = signedBytes w) :
    let left := w.certified.transcript
    let right := c.throughCertificate peer.beforeFinished.suite
    ∃ suite ∈ [aes128GcmSha256, aes256GcmSha384],
      left ≠ right ∧ transcriptHash suite left = transcriptHash suite right ∧
      (TranscriptHash.HasRandom (firstRandom b) left ∨
        (TranscriptHash.HasRandom (firstRandom b) (Wire.bytes b.clientHello) ∧
          Wire.frame 254 (transcriptHash suite (Wire.bytes b.clientHello)) <+: left)) := by
  have vb := valid_wire wire run
  have digest : KnownDigest w.before.suite := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, neg⟩, _⟩ := body
    exact negotiated_digest vb neg
  obtain ⟨suite, mem, left, right, eq⟩ :=
    common_digest digest offered (cancel_context (c := c) (peer := peer) same)
  exact ⟨suite, mem, different vb body omitted issued.1 (right.trans left.symm),
    eq, challenged_prefix vb body omitted left⟩

/-- Every earlier signer of an omitted transcript supplies a second input
to the *same* digest. The left input includes the recorded client's random
directly or by way of the synthetic retry message. -/
public theorem omitted_digest_inputs (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (omitted : b.sentinel = true) {op : Signing} (signer : Signed (g.log a ω v) op peer c)
    (same : c.signedBytes peer.beforeFinished.suite = signedBytes w) :
    let left := w.certified.transcript
    let right := c.throughCertificate peer.beforeFinished.suite
    ∃ suite ∈ [aes128GcmSha256, aes256GcmSha384],
      left ≠ right ∧ transcriptHash suite left = transcriptHash suite right ∧
      (TranscriptHash.HasRandom (firstRandom b) left ∨
        (TranscriptHash.HasRandom (firstRandom b) (Wire.bytes b.clientHello) ∧
          Wire.frame 254 (transcriptHash suite (Wire.bytes b.clientHello)) <+: left)) := by
  exact ideal_digest_inputs cap.2.2.2.2.2.1 cap.2.2.2.2.1 cap.2.2.2.2.2.2.1 omitted
    signer.issued (issued_suite honest a ω v signer.issued) same

/-- Pointwise interface to the exact challenge game. Only the output
correspondence is required here. Uniformity of a tape, eligibility, and
construction of a single player before sampling are separate obligations. -/
public theorem signed_omission_win (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (omission : SignedOmission (g.publicInput ω) (g.log a ω v) last b w) :
    ∃ op peer c, Signed (g.log a ω v) op peer c ∧ op.key = w.key ∧
      op.input = signedBytes w ∧
      ∀ player : Oracle.Player,
        let result := Oracle.run player (Circuit.octets (firstRandom b)) (fun _ q => (q.left, [])) []
        result.1 = Wire.bytes b.clientHello →
        result.2.left = w.certified.transcript →
        result.2.right = c.throughCertificate peer.beforeFinished.suite →
        TranscriptHash.Win (firstRandom b) player := by
  obtain ⟨flag, _, op, peer, c, signer, key, msg⟩ := omission
  refine ⟨op, peer, c, signer, key, signer.input.trans msg, ?_⟩
  intro player result first left right
  unfold TranscriptHash.Win
  dsimp only
  dsimp only [result] at first left right
  rw [first, left, right]
  exact omitted_digest_inputs honest cap flag signer msg

end TlsAuthentication.Foundations.Origins
