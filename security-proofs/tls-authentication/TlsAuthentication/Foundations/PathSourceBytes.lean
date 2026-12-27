module

public import TlsAuthentication.Certificate
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all X509

/-!
# Provenance of the original certificate octets

The verifier accepts some noncanonical encodings. Recover the bytes supplied
to its actual decoder instead of reconstructing an encoding of the decoded
certificate. This covers every entry, including intermediates.
-/

namespace TlsAuthentication.Foundations.Authority
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

private theorem items_in_encoding {lo hi : Nat} (xs : Vec UInt8 lo hi) :
    xs.items <:+: Codec.encode xs := by
  have flat : xs.items.flatMap Codec.encode = xs.items := List.flatMap_singleton' _
  change xs.items <:+: xs.encode
  simp only [Vec.encode,Vec.contents,flat]
  exact List.infix_append_right

private theorem entry_source {sent : List ExtensionType} {fuel : Nat}
    {bs : List UInt8} {certs : List Spec.X509.Certificate}
    (h : certificateEntries sent fuel bs = .ok certs) :
    ∀ c ∈ certs, ∃ raw, Spec.X509.decode raw = some c ∧ raw <:+: bs := by
  induction fuel generalizing bs certs with
  | zero =>
    cases bs <;> rw [certificateEntries] at h <;> cases h
    simp
  | succ n ih =>
    cases bs with
    | nil => rw [certificateEntries] at h; cases h; simp
    | cons b bs =>
      rw [certificateEntries] at h
      case x_2 => simp
      obtain ⟨⟨der,rest⟩,d,h⟩ := bind_ok h
      obtain ⟨leaf,hc,h⟩ := bind_ok h
      obtain ⟨⟨block,tail⟩,ext,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨others,parsed,h⟩ := bind_ok h
      cases h
      unfold decodeField at d ext
      have bytes : Codec.encode der ++ rest = b :: bs :=
        (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok d)
      have skip : Codec.encode block ++ tail = rest :=
        (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok ext)
      intro c mem
      rw [← bytes]
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨der.items,der_ok hc,(items_in_encoding der).trans List.infix_append_left⟩
      · obtain ⟨raw,decode,within⟩ := ih parsed _ later
        rw [← skip]
        exact ⟨raw,decode,(within.trans List.infix_append_right).trans List.infix_append_right⟩

/-- Every certificate returned by the successful TLS list parser has an
actual contiguous byte witness in the very same message body. -/
public theorem certificate_source {s : Session} {msg : Handshake}
    {leaf : Spec.X509.Certificate} {sent : List Spec.X509.Certificate}
    (h : parseServerCertificates s msg = .ok (leaf :: sent)) :
    ∀ c ∈ leaf :: sent, ∃ raw, Spec.X509.decode raw = some c ∧ raw <:+: msg.body.items := by
  unfold parseServerCertificates readCertificateEntries at h
  obtain ⟨⟨ctx,rest⟩,hc,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨list,hl,entries⟩ := bind_ok h
  unfold decodeField at hc
  unfold decodeWhole at hl
  have body : Codec.encode ctx ++ rest = msg.body.items :=
    (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok hc)
  have contents : Codec.encode list = rest :=
    (LawfulCodec.decodeExact_eq_some_iff _ _).mp (elim_ok hl)
  intro c mem
  obtain ⟨raw,decode,within⟩ := entry_source entries c mem
  rw [← body,← contents]
  exact ⟨raw,decode,(within.trans (items_in_encoding list)).trans List.infix_append_right⟩

end TlsAuthentication.Foundations.Authority
