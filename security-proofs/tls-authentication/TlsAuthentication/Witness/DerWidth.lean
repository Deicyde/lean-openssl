module

public import TlsAuthentication.Witness.Issuance
import all Asn1
import all X509

/-!
# DER widths for the Ed25519 certificate templates

At each SEQUENCE, both the number of length octets and the payload
width depend only on the widths of the encoded components. The two
width functions use zero vectors in the fixed-width BIT STRINGs and
never compute an Ed25519 public key or signature.
-/

namespace TlsAuthentication.Witness.Site.Issuance
open Spec.X509 Spec.Asn1

/-- A size witness only. These zero octets are not used for issuance. -/
@[expose] public def widthSample (t : TBSCertificate) (issuer : Spec.X509.Name) : Certificate :=
  Certificate.ofParts (body t issuer (Vector.replicate 32 0)) algorithm
    ⟨0, (Vector.replicate 64 0).toList⟩

@[expose] public def derWidth (t : TBSCertificate) (issuer : Spec.X509.Name) : Nat :=
  (widthSample t issuer).encode.length

@[expose] public def contentsWidth (t : TBSCertificate) (issuer : Spec.X509.Name) : Nat :=
  (widthSample t issuer).toTlv.contents.length

private theorem sequence_size (xs : List Tlv) :
    (Tlv.sequence xs).contents.length = (xs.map (fun t => t.encode.length)).sum := by
  simp only [Tlv.sequence, Tlv.ofComponents, List.length_flatten, List.map_map, Function.comp_def]

private theorem sequence_congr {xs ys : List Tlv}
    (h : (Tlv.sequence xs).contents.length = (Tlv.sequence ys).contents.length) :
    (Tlv.sequence xs).encode.length = (Tlv.sequence ys).encode.length := by
  simp only [Tlv.encode, List.length_append, h]
  rfl

private theorem bits_size {n : Nat} (a b : Vector UInt8 n) :
    (BitString.mk 0 a.toList).toTlv.encode.length =
      (BitString.mk 0 b.toList).toTlv.encode.length := by
  simp only [BitString.toTlv, Tlv.primitive, BitString.contents, Tlv.encode,
    List.length_append, List.length_cons, Vector.length_toList]

private theorem info_size (a b : Seed) :
    (info a).toTlv.encode.length = (info b).toTlv.encode.length := by
  unfold info SubjectPublicKeyInfo.toTlv
  apply sequence_congr
  simp only [sequence_size, List.map_cons, bits_size a b]

public theorem body_width (t : TBSCertificate) (issuer : Spec.X509.Name) (a b : Seed) :
    (body t issuer a).toTlv.encode.length = (body t issuer b).toTlv.encode.length := by
  unfold body TBSCertificate.toTlv
  apply sequence_congr
  simp only [sequence_size, List.map_append, List.map_cons, TBSCertificate.optionalTail,
    info_size a b]

private theorem payload_congr (t : TBSCertificate) (issuer : Spec.X509.Name) (a b : Seed)
    (x y : Vector UInt8 64) :
    (Certificate.ofParts (body t issuer a) algorithm ⟨0, x.toList⟩).toTlv.contents.length =
    (Certificate.ofParts (body t issuer b) algorithm ⟨0, y.toList⟩).toTlv.contents.length := by
  simp only [Certificate.ofParts, Certificate.toTlv, sequence_size, List.map_cons,
    body_width t issuer a b, bits_size x y]

public theorem contents_width (t : TBSCertificate) (issuer : Spec.X509.Name) (sk pk : Seed) :
    (signTbs sk (body t issuer pk)).toTlv.contents.length = contentsWidth t issuer :=
  payload_congr t issuer pk (Vector.replicate 32 0)
    (Spec.Ed25519.signature sk (body t issuer pk).toTlv.encode) (Vector.replicate 64 0)

public theorem der_width (t : TBSCertificate) (issuer : Spec.X509.Name) (sk pk : Seed) :
    (signTbs sk (body t issuer pk)).encode.length = derWidth t issuer := by
  have same := contents_width t issuer sk pk
  unfold contentsWidth Certificate.toTlv at same
  unfold derWidth Certificate.encode Certificate.toTlv
  exact sequence_congr same

end TlsAuthentication.Witness.Site.Issuance
