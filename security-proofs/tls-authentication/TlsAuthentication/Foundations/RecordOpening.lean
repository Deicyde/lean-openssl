module

public import TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Channel
import all tls.Wire.PresentationTheorems
import all tls.Wire.Presentation
import all tls.Records.Protection
import all tls.Wire
import all Endian
import all EndianTheorems

/-!
# The TLS packet bound preserves every successful opening

The record oracle tests the tag even before checking inner syntax. The cap
on a terminal candidate must never rule out an actual successful opening.
-/
namespace TlsAuthentication.Foundations.Channel
open Targets Spec.Tlsrecord Spec.Tlsext Spec.Tls13

private theorem header_width (h : Header) : (Codec.encode h).length = 5 := by
  change (Codec.encode h.type ++ (Codec.encode h.legacy_record_version ++
    Codec.encode h.length)).length = 5
  have size (v : UInt16) : (Codec.encode v).length = 2 := by
    change (Spec.Endian.beFixedBytes 2 ⟨v.toNat, _⟩).length = _
    exact Spec.Endian.length_beFixedBytes _ _
  rw [List.length_append, List.length_append, size, size]
  rfl

/-- If the exact reference receiver accepts, the bounded integrity game
accepts the very same packet as tag-valid at the same sequence number. -/
public theorem authenticated_of_unprotect {s : Suite} {key iv packet : Bytes}
    {hiv : 8 ≤ iv.length} {n : Nat} {plain : TLSInnerPlaintext}
    (small : n < 2^64 - 1)
    (accepted : unprotect s key iv hiv (UInt64.ofNat n) packet = .ok plain) :
    authenticated s key iv n packet := by
  letI : LawfulCodec Header :=
    LawfulCodec.ofFields (β := Header) (fun h => (h.type, h.legacy_record_version, h.length))
      (fun h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  unfold unprotect at accepted
  split at accepted
  · cases accepted
  rename_i header enc decoded
  split at accepted
  · cases accepted
  rename_i len
  split at accepted
  · cases accepted
  rename_i allowed
  split at accepted
  · cases accepted
  split at accepted
  · cases accepted
  split at accepted
  · cases accepted
  rename_i inner opened
  have cap : enc.length ≤ maxCiphertextLength := by
    unfold headerAlert at allowed
    split at allowed
    · cases allowed
    split at allowed
    · cases allowed
    split at allowed
    · cases allowed
    omega
  have frame : Codec.encode header ++ enc = packet :=
    (LawfulCodec.decode_eq_some_iff _ _ _).mp decoded
  rw [← frame]
  refine ⟨hiv, small, ?_, ?_, ?_⟩
  · rw [List.length_append, header_width]; omega
  · rw [List.length_append, header_width]; omega
  · rw [← header_width header, List.take_left, List.drop_left, opened]
    rfl

end TlsAuthentication.Foundations.Channel
