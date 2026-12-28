module

public import TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Signature
import all TlsAuthentication.Handshake
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.KeySchedule
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Size and verification of the captured signature payload

The directory handle is charged to the actual public encoding. The
signed input contains the client's negotiated transcript hash. The
signature bound comes directly from its parsed TLS vector. No claim is
made here about the cost of computing these values from the public tape.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment Spec.TlsClient Spec.Tlsext Spec.Tls13
open Spec.Tlsext.Presentation

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {r : Recorder}
  {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

private theorem public_directory (p : PublicInput) :
    p.directory.length ≤ (Circuit.initialBits p).length := by
  unfold Circuit.initialBits
  rw [List.length_append]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  unfold Circuit.vectorBits
  rw [List.length_append]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  induction p.directory with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    have stop : 0 < (Circuit.natBits g.stop).length := by
      simp only [Circuit.natBits, List.length_append, List.length_cons, List.length_nil]
      omega
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- Each directory entry contributes bits to the charged authority input. -/
public theorem directory_length (cost : Adequate d plan en q) {ω : Ω}
    (hw : d.law.support ω) : (d.publicInput ω).directory.length ≤ q.endpoint := by
  have size := cost.size.material ω hw
  simp only [authorityInput, List.length_append] at size
  have bound := public_directory (d.game.publicInput ω)
  change (d.game.publicInput ω).directory.length ≤ q.endpoint
  omega

public theorem tag_small (alg : SignatureScheme) : tag alg < 8 := by
  unfold tag
  repeat' first | split | decide

private theorem signature_length (cv : CertificateVerify) :
    cv.signature.items.length < 2^16 := by
  have le := cv.signature.le_ceiling
  have flat : cv.signature.items.flatMap Codec.encode = cv.signature.items :=
    List.flatMap_singleton' _
  rw [flat] at le
  omega

/-- The actual signed content consists of 98 context bytes and the
negotiated 32- or 48-byte digest. -/
public theorem signed_length {addr : Vector UInt8 4} {x : Sample}
    (cap : Captured r addr x view last t b w) :
    (signedBytes w).length = 130 ∨ (signedBytes w).length = 146 := by
  have digest := Origins.captured_digest cap
  have size : (signedBytes w).length =
      98 + (transcriptHash w.before.suite w.certified.transcript).length := by
    change (List.replicate 64 (0x20 : UInt8) ++
      "TLS 1.3, server CertificateVerify".toUTF8.toList ++ [0] ++
      transcriptHash w.before.suite w.certified.transcript).length = _
    rw [List.length_append, List.length_append, List.length_append, List.length_replicate]
    rw [show "TLS 1.3, server CertificateVerify".toUTF8.toList.length = 33 by decide +kernel]
    rfl
  rw [size, transcriptHash, Vector.length_toList]
  rcases digest with h | h
  · rw [h]
    exact Or.inl rfl
  · rw [h]
    exact Or.inr rfl

/-- Any exact copy from a captured handshake is already an accepting
move under its directory key in the game's draw-aware verification relation. -/
public theorem copies_verified {addr : Vector UInt8 4} {x : Sample} {p : PublicInput}
    {m : Oracle.Move} (cap : Captured r addr x view last t b w) (copy : Copies p w m) :
    m.tag < 8 ∧ m.index < p.directory.length ∧
    (m.left.length = 130 ∨ m.left.length = 146) ∧
    m.left.length < 2^16 ∧ m.right.length < 2^16 ∧
    ∃ entry alg, p.directory[m.index]? = some entry ∧ entry.key = w.key ∧
      scheme m.tag = some alg ∧ Accepts entry.key alg m.left m.right := by
  obtain ⟨⟨entry, found, key⟩, msg, payload⟩ := copy
  obtain ⟨cv, parsed, _, _, valid⟩ := accepts_of_evidence cap.2.2.2.2.2.2.2
  obtain ⟨alg, sig⟩ := payload cv parsed
  have idx : m.index < p.directory.length := by
    apply Nat.lt_of_not_ge
    intro outside
    rw [List.getElem?_eq_none outside] at found
    contradiction
  have size := signed_length cap
  rw [msg, sig, alg]
  refine ⟨tag_small _, idx, size, by omega, signature_length _, entry, cv.algorithm, found,
    key, captured_tag cap parsed, ?_⟩
  rw [key]
  exact valid

/-- Authorization supplies a public handle, and the checked parser
uniquely determines the signature payload and its scheme. -/
public theorem captured_copies {addr : Vector UInt8 4} {x : Sample} {p : PublicInput}
    (cap : Captured r addr x view last t b w) (allowed : p.Allows p.cfg.host w.key) :
    ∃ m : Oracle.Move, Copies p w m := by
  obtain ⟨entry, member, _, key, _⟩ := allowed
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
  obtain ⟨cv, parsed, _⟩ := accepts_of_evidence cap.2.2.2.2.2.2.2
  refine ⟨⟨tag cv.algorithm, i, signedBytes w, cv.signature.items⟩,
    ⟨entry, (List.getElem?_eq_getElem hi).trans (congrArg some eq), key⟩, rfl, ?_⟩
  intro other parse
  obtain rfl := parsed_unique parsed parse
  exact ⟨rfl, rfl⟩

/-- The supported captured execution supplies a bounded, verified move.
This statement is pointwise and does not choose a player after sampling. -/
public theorem captured_payload (cost : Adequate d plan en q) {a : d.Attacker} {ω : Ω}
    (hw : d.law.support ω) (cap : Captured r d.address (d.game.sample a ω) view last t b w)
    (allowed : (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key) :
    ∃ m : Oracle.Move, Copies (d.publicInput ω) w m ∧ m.tag < 8 ∧
      m.index < q.endpoint ∧ m.index < 2^q.endpoint ∧
      (m.left.length = 130 ∨ m.left.length = 146) ∧
      m.left.length < 2^16 ∧ m.right.length < 2^16 ∧
      ∃ entry alg, (d.publicInput ω).directory[m.index]? = some entry ∧ entry.key = w.key ∧
        scheme m.tag = some alg ∧ Accepts entry.key alg m.left m.right := by
  obtain ⟨m, copy⟩ := captured_copies cap allowed
  obtain ⟨tagged, idx, rest⟩ := copies_verified cap copy
  have lt := Nat.lt_of_lt_of_le idx (directory_length cost hw)
  exact ⟨m, copy, tagged, lt, Nat.lt_trans lt Nat.lt_two_pow_self, rest⟩

end TlsAuthentication.Foundations.Signatures
