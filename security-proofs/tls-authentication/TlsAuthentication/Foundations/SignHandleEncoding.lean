module

public import TlsAuthentication.Foundations.SignHandleKeys
import Asn1Theorems
import all PrimeCurves
import all TlsAuthentication.Foundations.DrawSourceWidths
import all tls.Messages.Validation
import all Asn1
import all EndianTheorems
import all Ecdsa
import all RsaVerify
import all CeilDiv

/-!
# Byte limits from the signature encodings

The RSA check permits a shorter input, but never more octets than the
modulus. For ECDSA both parsed integers must be in the verifier's range.
The DER inverse theorem then bounds the whole original input, including
length and tag octets.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Payload
open Targets Spec.TlsClient Spec.Tlsext Spec.Asn1 Spec.Ecdsa Spec.RsaVerify

variable {sig msg : Bytes}

public theorem rsa_length {H : Spec.HashFunction} {n e salt : Nat}
    (ok : pssVerify H n e msg sig salt = true) : sig.length ≤ 2048 := by
  unfold pssVerify at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i bound
  split at ok
  · contradiction
  rename_i _ applied
  unfold rsavp1 at applied
  split at applied
  · rename_i valid
    have pass := (Bool.and_eq_true_iff.mp valid).1
    simp only [publicKeyOk,Bool.and_eq_true,decide_eq_true_eq] at pass
    unfold modulusLength Spec.ceilDiv at bound
    omega
  contradiction

private theorem der_integer {x : Nat} (hx : x < 2^521) :
    (intTlv x).encode.length ≤ 68 := by
  have size : x.log2 < 521 := by
    by_cases zero : x = 0
    · subst x; decide
    exact (Nat.log2_lt zero).mpr hx
  have content : (intOctets x).length ≤ 66 := by
    rw [intOctets,Spec.Endian.length_beFixedBytes,intByteLen,magnitudeBits,
      ite_eq_right (by omega),Int.toNat_natCast]
    omega
  have tag : (encodeTag .universal false tagInt).length = 1 := by decide
  simp only [intTlv,Tlv.primitive,Tlv.encode,List.length_append,tag]
  rw [encodeLength,ite_eq_left (by omega)]
  simp only [List.length_cons,List.length_nil]
  omega

private theorem integer_of_read {t : Tlv} {i : Int}
    (ok : int? t = some i) (pos : 0 ≤ i) : t = intTlv i.toNat := by
  obtain ⟨c,first,result⟩ := Option.bind_eq_some_iff.mp ok
  unfold primitive? at first
  split at first
  · rename_i shape
    obtain rfl := Option.some.inj first
    split at result
    · rename_i minimal
      have eq := Option.some.inj result
      rw [Int.toNat_of_nonneg pos,←eq,intTlv,Tlv.primitive,minimal,←shape.1,←shape.2.1,
        ←shape.2.2]
    contradiction
  contradiction

private theorem read_pair {r s : Nat}
    (ok : decodeSigValue sig = some (r,s)) :
    sig = (Tlv.sequence [intTlv r,intTlv s]).encode := by
  unfold decodeSigValue at ok
  split at ok
  · rename_i t outer
    have bytes := ((readTlv_eq_some_iff _ _ _).mp outer).2
    split at ok
    · rename_i a b pair
      split at ok
      · rename_i pos
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        obtain ⟨ts,seq,values⟩ := Option.map_eq_some_iff.mp pair
        obtain ⟨x,xs,rfl,one,rest⟩ := List.map_eq_cons_iff.mp values
        obtain ⟨y,ys,rfl,two,last⟩ := List.map_eq_cons_iff.mp rest
        obtain rfl := List.map_eq_nil_iff.mp last
        rw [integer_of_read one pos.1,integer_of_read two pos.2] at seq
        unfold sequence? Tlv.components at seq
        split at seq
        · rename_i kind
          split at seq
          · rename_i k
            have inside := ((readTlvs_eq_some_iff _ _).mp seq).2
            rw [bytes,List.append_nil]
            apply congrArg Tlv.encode
            rw [Tlv.sequence,Tlv.ofComponents,←inside,←kind.1,←kind.2,←k]
          contradiction
        contradiction
      contradiction
    contradiction
  contradiction

private theorem der_pair {r s : Nat} (hr : r < 2^521) (hs : s < 2^521)
    (ok : decodeSigValue sig = some (r,s)) : sig.length ≤ 139 := by
  let t := Tlv.sequence [intTlv r,intTlv s]
  have content : t.contents.length ≤ 136 := by
    have first := der_integer hr
    have second := der_integer hs
    simp only [t,Tlv.sequence,Tlv.ofComponents,List.map_cons,List.map_nil,
      List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil]
    omega
  have field : (encodeLength t.contents.length).length ≤ 2 := by
    unfold encodeLength
    split
    · simp
    rename_i ge
    rw [List.length_cons,Spec.Endian.length_beFixedBytes,octetCount]
    have small : t.contents.length.log2 < 8 :=
      (Nat.log2_lt (by omega : t.contents.length ≠ 0)).mpr (by omega)
    omega
  have eq : sig = t.encode := read_pair ok
  have tag : (encodeTag t.tagClass t.constructed t.tagNumber).length = 1 := by
    change (encodeTag .universal true tagSequence).length = 1
    decide
  rw [eq,Tlv.encode,List.length_append,List.length_append,tag]
  omega

set_option exponentiation.threshold 600 in
public theorem ec_length {r s : Nat} {scheme : SignatureScheme} {c : Curve}
    {digest : Spec.Sha2.Variant} (alg : ecdsaSchemes.lookup scheme = some (c,digest))
    (ok : decodeSigValue sig = some (r,s))
    (valid : (inRange c r && inRange c s) = true) : sig.length ≤ 139 := by
  have table : (ecdsaSchemes.map Prod.snd).all (fun x => decide (x.1.n ≤ 2^521)) = true :=
    by decide
  have max : c.n ≤ 2^521 := of_decide_eq_true (List.all_eq_true.mp table _
    (Targets.Recorder.DrawSource.lookup_mem alg))
  simp only [inRange,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact der_pair (by omega) (by omega) ok

end TlsAuthentication.Foundations.Signatures.Order.Payload
