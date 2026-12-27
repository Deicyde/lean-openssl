module

public import TlsAuthentication.Foundations.PKI
import X509Theorems
import BerTheorems
import Asn1Theorems
import all X509
import all Asn1
import all Ber
import all CertChain
import all Extensions
import all PathBuilding
import all tls.CertificatePolicy

/-!
# Interpreting a signed TBSCertificate inside an arbitrary received certificate

The received outer encoding may be BER. For a DER issuer ledger, equality
of the *signed bytes* suffices to recover the same TBSCertificate even
when the outer algorithm or signature was re-encoded.
-/

namespace TlsAuthentication.Foundations.Authority
open Spec.Asn1 Spec.X509 Spec.CertChain Targets

private theorem first_component {t x : Tlv} {bs : Bytes} {tail : List (Tlv × Bytes)}
    (h : berSequence? t = some ((x,bs) :: tail)) :
    ∃ rest unused, readBer (bs ++ rest) = some (x,unused) := by
  unfold berSequence? at h
  split at h
  · unfold berElements elementsWith at h
    generalize t.contents = raw at h
    cases raw with
    | nil => simp [elementsWith.go] at h
    | cons a as =>
      rw [List.length_cons, elementsWith.go] at h <;> try simp
      split at h
      · rename_i y rest read
        obtain ⟨ys, _, pair⟩ := Option.map_eq_some_iff.mp h
        cases pair
        exact ⟨(a :: as).drop ((a :: as).length - rest.length), rest, by
          rw [List.take_append_drop]; exact read⟩
      · contradiction
  · contradiction

private theorem tbs_component {c : Certificate} {t : Tlv} (h : Certificate.ofTlv? t = some c) :
    ∃ x rest unused, readBer (c.tbsOctets ++ rest) = some (x,unused) ∧
      TBSCertificate.ofTlv? x = some c.tbsCertificate := by
  unfold Certificate.ofTlv? at h
  split at h
  · rename_i x bs _ _ _ _ head
    obtain ⟨rest, unused, read⟩ := first_component head
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨tbs, parsed, _, _, _, _, rfl⟩ := h
    exact ⟨x, rest, unused, read, parsed⟩
  · contradiction

private theorem decode_component {c : Certificate} {raw : Bytes}
    (h : Spec.X509.decode raw = some c) : ∃ t, Certificate.ofTlv? t = some c := by
  unfold Spec.X509.decode at h
  split at h
  · rename_i x hx
    cases h
    unfold decodePrefix at hx
    obtain ⟨⟨t,_⟩, _, ok⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨y, read, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> cases ok
    exact ⟨t,read⟩
  · contradiction

/-- Only the certificate recorded by the issuer must have a DER encoding.
The received certificate is constrained solely by the actual decoder. -/
public theorem tbs_eq {recorded received : Certificate} {bytes : Bytes}
    (canonical : recorded.Valid) (parsed : Spec.X509.decode bytes = some received)
    (same : recorded.tbsOctets = received.tbsOctets) :
    recorded.tbsCertificate = received.tbsCertificate := by
  have short := hasLength_of_mem canonical.1 (t := recorded.tbsCertificate.toTlv)
    (by simp)
  have part (c : Certificate) (h : ∃ t, Certificate.ofTlv? t = some c)
      (eq : recorded.tbsOctets = c.tbsOctets) :
      TBSCertificate.ofTlv? recorded.tbsCertificate.toTlv = some c.tbsCertificate := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨x, rest, unused, read, decode⟩ := tbs_component ht
    have bound : recorded.tbsCertificate.toTlv.tagNumber < tagNumberBound := by
      change tagSequence < tagNumberBound
      decide +kernel
    have ne : recorded.tbsCertificate.toTlv ≠ ⟨.universal, false, 0, []⟩ := by
      intro e
      exact Bool.noConfusion (show true = false from congrArg Tlv.constructed e)
    rw [← eq, canonical.2.2.2.2.1, readBer_encode _ _ short bound ne] at read
    cases read
    exact decode
  exact Option.some.inj ((part recorded ⟨_, Certificate.ofTlv?_toTlv _ canonical⟩ rfl).symm.trans
    (part received (decode_component parsed) same))

/-- The authority only needs distinguished signed encodings in its own
finite issuance ledger. This is checked separately for the example CA. -/
@[expose] public def Canonical (ca : Authority) : Prop :=
  ∀ e ∈ ca.issued, ∀ child, Spec.X509.decode e.child = some child → child.Valid

end TlsAuthentication.Foundations.Authority
