module

public import TlsAuthentication.Witness.Issuance
import all TlsAuthentication.Witness.Issuance
import all Asn1
import all Ber
import all X509

/-!
# DER public-key encoding for the Ed25519 certificate constructor

The 32 octets are arbitrary. The decoder reads a definite-length sequence
and skips its contents. The encoded key itself is recovered by read_key.
-/

namespace TlsAuthentication.Witness.Site.Issuance
open Targets Spec.X509 Spec.Asn1

private theorem key_bits (pk : Seed) :
    (BitString.mk 0 pk.toList).toTlv.encode = 3 :: 33 :: 0 :: pk.toList := by
  rw [BitString.toTlv, Tlv.encode]
  simp only [Tlv.primitive, BitString.contents, List.length_cons, Vector.length_toList]
  rfl

/-- The full 44-byte SubjectPublicKeyInfo. The algorithm identifier has
no parameters, and the BIT STRING has zero unused bits. -/
public theorem info_der (pk : Seed) :
    (info pk).toTlv.encode = [48,42,48,5,6,3,43,101,112,3,33,0] ++ pk.toList := by
  have alg : algorithm.toTlv.encode = [48,5,6,3,43,101,112] := by decide +kernel
  rw [info, SubjectPublicKeyInfo.toTlv, Tlv.encode]
  simp only [Tlv.sequence, Tlv.ofComponents, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, alg, key_bits, List.length_append, List.length_cons,
    List.length_nil, Vector.length_toList]
  rfl

public theorem info_length (pk : Seed) : (info pk).toTlv.encode.length = 44 := by
  rw [info_der, List.length_append, Vector.length_toList]
  rfl

private theorem read_sequence (bs : Bytes) (len : bs.length = 42) :
    keyDecodersRead (48 :: 42 :: bs) = true := by
  have tag : readBerIdentifier (48 :: 42 :: bs) = some (.universal,true,16,42 :: bs) := by rfl
  have size : readBerLength (42 :: bs) = some (some 42,bs) := by rfl
  unfold keyDecodersRead keyDecodersRest
  rw [keyDecodersRest.go, tag]
  simp only [Option.bind_eq_bind, Option.bind_some, size, List.length_cons, len, List.drop_eq_nil_of_le
    (Nat.le_of_eq len)]
  rfl

/-- The exact pinned OpenSSL decoder accepts the SPKI of every 32-byte key.
Curve membership and proof of possession are outside this format check. -/
public theorem info_valid (pk : Seed) : (info pk).valid = true := by
  have alg : algorithm.valid = true := by decide +kernel
  have rd : keyDecodersRead (info pk).toTlv.encode = true := by
    rw [info_der]
    apply read_sequence
    simp
  rw [SubjectPublicKeyInfo.valid, rd]
  simp only [info, alg, bits_valid, Bool.and_true]

end TlsAuthentication.Witness.Site.Issuance
