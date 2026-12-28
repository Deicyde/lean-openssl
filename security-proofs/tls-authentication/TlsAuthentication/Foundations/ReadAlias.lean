module

public import TlsAuthentication.Foundations.PathAlias
public import TlsAuthentication.Foundations.ReadAliasBer
import all TlsAuthentication.Foundations.PathAlias
import all TlsAuthentication.Foundations.ReadAliasBer
import all X509
import all Asn1
import all Ber

/-!
# The signed bytes determine the parsed TBSCertificate on both sides

No distinguished-encoding premise is required for either certificate.
The proof uses the two exact BER prefixes recorded by the X.509 decoder.
-/

namespace TlsAuthentication.Foundations.Authority
open Spec.Asn1 Spec.X509 Targets

private theorem recover_first {t x : Tlv} {bs : Bytes} {tail : List (Tlv × Bytes)}
    (h : berSequence? t = some ((x,bs) :: tail)) :
    BerPrefix.recover bs = some x := by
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
        exact BerPrefix.recover_of_read read
      · contradiction
  · contradiction

private theorem recover_tbs {raw : Bytes} {c : Certificate}
    (decoded : Spec.X509.decode raw = some c) :
    (BerPrefix.recover c.tbsOctets).bind TBSCertificate.ofTlv? = some c.tbsCertificate := by
  obtain ⟨t, h⟩ := decode_component decoded
  unfold Certificate.ofTlv? at h
  split at h
  · rename_i x bs _ _ _ _ head
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨tbs, parsed, _, _, _, _, rfl⟩ := h
    dsimp only
    rw [recover_first head]
    exact parsed
  · contradiction

/-- This works for any pair of successfully decoded certificates, including
indefinite lengths, nonminimal BER headers, and different outer signatures. -/
public theorem tbs_eq_of_decode {recorded received : Certificate} {raw bytes : Bytes}
    (ledger : Spec.X509.decode raw = some recorded)
    (parsed : Spec.X509.decode bytes = some received)
    (same : recorded.tbsOctets = received.tbsOctets) :
    recorded.tbsCertificate = received.tbsCertificate := by
  have a := recover_tbs ledger
  rw [same] at a
  exact Option.some.inj (a.symm.trans (recover_tbs parsed))

end TlsAuthentication.Foundations.Authority
