module

public import TlsAuthentication.Foundations.PKI
public import TlsAuthentication.Foundations.PathSourceBytes
import all TlsAuthentication.Foundations.PathSourceBytes
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Recovering a certificate from a single guessed byte offset

Each candidate offset refers to the three-byte TLS length field. The original
opaque-vector decoder determines where the certificate ends, regardless of the
following extensions or the number of later entries. No second guess about
length, re-encoding, or the certificate chain is needed.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

/-- Decode the same opaque field as the TLS CertificateEntry parser.
An invalid offset or a truncated field yields the empty string. -/
@[expose] public def candidateAt (body : Bytes) (i : Nat) : Bytes :=
  match Codec.decode (α := Vec UInt8 0 (2^24 - 1)) (body.drop i) with
  | some (field,_) => field.items
  | none => []

private theorem field_in_entries {sent : List ExtensionType} {fuel : Nat}
    {bs : Bytes} {certs : List Spec.X509.Certificate}
    (h : certificateEntries sent fuel bs = .ok certs) :
    ∀ c ∈ certs, ∃ field : Vec UInt8 0 (2^24 - 1),
      Spec.X509.decode field.items = some c ∧ Codec.encode field <:+: bs := by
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
      · exact ⟨der,der_ok hc,List.infix_append_left⟩
      · obtain ⟨field,decode,within⟩ := ih parsed _ later
        rw [← skip]
        exact ⟨field,decode,(within.trans List.infix_append_right).trans List.infix_append_right⟩

private theorem at_field {body : Bytes} {field : Vec UInt8 0 (2^24 - 1)}
    (inside : Codec.encode field <:+: body) :
    ∃ i, i < body.length ∧ candidateAt body i = field.items := by
  obtain ⟨pre,post,rfl⟩ := inside
  refine ⟨pre.length,?_,?_⟩
  · have pos : (Codec.encode field).length ≠ 0 :=
      fun eq => LawfulCodec.encode_ne_nil field (List.eq_nil_of_length_eq_zero eq)
    rw [List.length_append,List.length_append]
    omega
  · have read : Codec.decode (Codec.encode field ++ post) = some (field,post) :=
      (LawfulCodec.decode_eq_some_iff _ _ _).mpr rfl
    rw [candidateAt,List.append_assoc,List.drop_left,read]

/-- Every decoded certificate, including each intermediate, is recoverable
from the original message body by one in-range starting offset. -/
public theorem certificate_index {s : Session} {msg : Handshake}
    {leaf : Spec.X509.Certificate} {sent : List Spec.X509.Certificate}
    (h : parseServerCertificates s msg = .ok (leaf :: sent)) :
    ∀ c ∈ leaf :: sent, ∃ i, i < msg.body.items.length ∧
      Spec.X509.decode (candidateAt msg.body.items i) = some c ∧
      candidateAt msg.body.items i <:+: msg.body.items := by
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
  obtain ⟨field,decode,within⟩ := field_in_entries entries c mem
  have located : Codec.encode field <:+: msg.body.items := by
    rw [← body,← contents]
    exact (within.trans (items_in_encoding list)).trans List.infix_append_right
  obtain ⟨i,lt,read⟩ := at_field located
  exact ⟨i,lt,by rw [read]; exact decode,by rw [read]; exact (items_in_encoding field).trans located⟩

end TlsAuthentication.Foundations.Authority
