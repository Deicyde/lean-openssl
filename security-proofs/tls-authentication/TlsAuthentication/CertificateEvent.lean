module

public import TlsAuthentication.Obligations
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Events
import all tls.Wire
import all tls.Wire.Presentation
import all X509

/-! # The validated leaf and the pre-validation certificate event

The driver and verifier parse a server Certificate separately. The event parser permits
partial lists. On an accepted certificate the two decoders agree on the first entry.
-/

namespace TlsAuthentication
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

private theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h

private theorem elim_ok {α : Type} {x : Option α} {a : α} {e : AlertDescription}
    (h : x.elim (Except.error e) Except.ok = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some b => cases h; rfl

private theorem der_ok {der : List UInt8} {leaf : Spec.X509.Certificate}
    (h : certificateOf der = .ok leaf) : Spec.X509.decode der = some leaf := by
  unfold certificateOf at h
  unfold Spec.X509.decode
  split at h
  · rename_i c he
    cases h
    rw [he]
  · cases h
  · cases h

private theorem first_entry {sent : List ExtensionType} {fuel : Nat} {bs : List UInt8}
    {leaf : Spec.X509.Certificate} {others : List Spec.X509.Certificate}
    (h : certificateEntries sent fuel bs = .ok (leaf :: others)) :
    ∃ tail, entryCertificates fuel bs = leaf :: tail := by
  cases bs with
  | nil => rw [certificateEntries] at h; cases h
  | cons b bs =>
    cases fuel with
    | zero => rw [certificateEntries] at h; cases h
    | succ n =>
      rw [certificateEntries] at h
      case x_2 => simp
      obtain ⟨⟨der, rest⟩, d, h⟩ := bind_ok h
      obtain ⟨c, hc, h⟩ := bind_ok h
      obtain ⟨⟨block, rest'⟩, ext, h⟩ := bind_ok h
      repeat obtain ⟨_, _, h⟩ := bind_ok h
      cases h
      unfold decodeField at d ext
      rw [entryCertificates, elim_ok d]
      dsimp only
      rw [der_ok hc]
      dsimp only
      rw [elim_ok ext]
      exact ⟨_, rfl⟩

private theorem reported_leaf {s : Session} {msg : Handshake}
    {leaf : Spec.X509.Certificate} {others : List Spec.X509.Certificate}
    (tag : msg.msg_type = HandshakeType.certificate)
    (h : parseServerCertificates s msg = .ok (leaf :: others)) :
    ∃ tail, parseServerMessage msg = .certificate (leaf :: tail) := by
  unfold parseServerCertificates readCertificateEntries at h
  obtain ⟨⟨ctx, rest⟩, hc, h⟩ := bind_ok h
  obtain ⟨_, chk, h⟩ := bind_ok h
  obtain ⟨list, hl, he⟩ := bind_ok h
  have body : msg.body.items = ctx :: rest := by
    unfold decodeField at hc
    have e := elim_ok hc
    cases eq : msg.body.items with
    | nil => rw [eq] at e; cases e
    | cons x xs =>
      rw [eq] at e
      change some (x, xs) = some (ctx, rest) at e
      cases e
      rfl
  have zero : ctx = 0 := by
    unfold check at chk
    split at chk
    · exact beq_iff_eq.mp (by assumption)
    · cases chk
  obtain ⟨tail, entry⟩ := first_entry he
  unfold decodeWhole at hl
  refine ⟨tail, ?_⟩
  unfold parseServerMessage
  dsimp only
  rw [tag, body, zero]
  simp only [show HandshakeType.certificate ≠ HandshakeType.server_hello by decide,
    show HandshakeType.certificate ≠ HandshakeType.encrypted_extensions by decide,
    show HandshakeType.certificate ≠ HandshakeType.certificate_request by decide,
    ↓reduceIte, elim_ok hl, Option.map_some, entry]
  rfl

/-- The incoming server Certificate in this exact trace reports the public key used
by the successful handshake, even though reporting precedes certificate validation. -/
public theorem Flight.Checked.reported {cfg : Config} {t : Trace} {w : Flight} {es : List Event}
    (h : w.Checked cfg t)
    (seen : ∀ m, Step.incoming m ∈ t → Event.serverMessage (parseServerMessage m.toHandshake) ∈ es) :
    Experiment.ReportedKey es w.key := by
  obtain ⟨tag, _, _, _, _, _, _, _, _, _, start, valid, _⟩ := h
  obtain ⟨leaf, others, _, parsed, key, _⟩ := valid
  obtain ⟨tail, report⟩ := reported_leaf tag parsed
  obtain ⟨pre, eq⟩ := start
  have event := seen w.certificate (eq ▸ List.mem_append_right pre List.mem_cons_self)
  rw [report] at event
  exact ⟨leaf, tail, event, key⟩

end TlsAuthentication
