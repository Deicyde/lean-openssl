module

public import TlsAuthentication.Foundations.DrawSourcePath
public import TlsAuthentication.Certificate
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all EndianTheorems
import all X509

/-! # A wire-size bound on the number of public path-building draws -/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

private theorem vec {lo hi : Nat} (v : Vec UInt8 lo hi) :
    (Codec.encode v).length = lengthFieldWidth hi + v.items.length := by
  change v.encode.length = _
  have flat : v.items.flatMap Codec.encode = v.items := List.flatMap_singleton' _
  unfold Vec.encode
  rw [List.length_append,Spec.Endian.length_beFixedBytes,Vec.contents,flat]

private theorem entries {sent : List ExtensionType} {fuel : Nat}
    {bs : List UInt8} {certs : List Spec.X509.Certificate}
    (h : certificateEntries sent fuel bs = .ok certs) :
    6 * certs.length ≤ bs.length := by
  induction fuel generalizing bs certs with
  | zero =>
    cases bs <;> rw [certificateEntries] at h <;> cases h
    exact Nat.le_refl _
  | succ n ih =>
    cases bs with
    | nil => rw [certificateEntries] at h; cases h; exact Nat.le_refl _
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
      have pos : 0 < der.items.length := by
        apply List.length_pos_iff.mpr
        intro nil
        have dec := der_ok hc
        rw [nil,show Spec.X509.decode [] = none from rfl] at dec
        contradiction
      have := ih parsed
      rw [← bytes,← skip,List.length_append,List.length_append,List.length_cons,vec,vec,
        show lengthFieldWidth (2^24-1) = 3 by decide +kernel,
        show lengthFieldWidth (2^16-1) = 2 by decide +kernel]
      omega

/-- Each successfully parsed entry has two length fields and a nonempty
certificate. The outer vector and context contribute four more bytes. -/
public theorem parsed_size {s : Session} {msg : Handshake} {certs : List Spec.X509.Certificate}
    (h : parseServerCertificates s msg = .ok certs) :
    4 + 6 * certs.length ≤ msg.body.items.length := by
  unfold parseServerCertificates readCertificateEntries at h
  obtain ⟨⟨ctx,rest⟩,hc,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨list,hl,parsed⟩ := bind_ok h
  unfold decodeField at hc
  unfold decodeWhole at hl
  have body : Codec.encode ctx ++ rest = msg.body.items :=
    (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok hc)
  have contents : Codec.encode list = rest :=
    (LawfulCodec.decodeExact_eq_some_iff _ _).mp (elim_ok hl)
  have := entries parsed
  rw [← body,← contents,List.length_append,show (Codec.encode ctx).length = 1 by rfl,
    vec,show lengthFieldWidth (2^24-1) = 3 by decide +kernel]
  omega

end TlsAuthentication.Targets.Recorder.DrawSource
