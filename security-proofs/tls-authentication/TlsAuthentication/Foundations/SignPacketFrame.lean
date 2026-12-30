module

public import TlsAuthentication.Foundations.SignHandleLength
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Signature
import all TlsAuthentication.Handshake
import all tls.Messages.Extensions
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all Endian

/-!
# The CertificateVerify bytes on the captured handshake stream

Invert the two parsing steps. The second decoder is exact, so the
remaining bytes of this frame are precisely the checked signature.
The outer offset includes the optional CertificateRequest.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Targets.Recorder Circuit Composition Experiment Online
open Spec.TlsClient Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

@[expose] public def hi (n : Nat) : UInt8 := UInt8.ofNat (n / 256)
@[expose] public def lo (n : Nat) : UInt8 := UInt8.ofNat n

private theorem beTwo (w : Nat) (hw : w = 2) (n : Nat) (hn : n < 256^2) :
    Spec.Endian.beFixedBytes w ⟨n % UInt8.size^w,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      [hi n,lo n] := by
  subst w
  simp only [Spec.Endian.beFixedBytes,Spec.Endian.leFixedBytes,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append,UInt8.size,hi,lo,Nat.mod_eq_of_lt hn]
  rw [show ∀ n : Nat, UInt8.ofNat (n % 256) = UInt8.ofNat n from fun _ => UInt8.ofNat_mod_size,
      show ∀ n : Nat, UInt8.ofNat (n % 256) = UInt8.ofNat n from fun _ => UInt8.ofNat_mod_size]

private theorem vector_bytes (v : Vec UInt8 0 (2^16-1)) :
    Codec.encode v = [hi v.items.length,lo v.items.length] ++ v.items := by
  have items : v.contents = v.items := List.flatMap_singleton' v.items
  have le : v.contents.length ≤ 2^16 - 1 := v.le_ceiling
  change v.encode = _
  rw [Vec.encode,beTwo _ (by decide +kernel) _ (by omega),items]

public theorem parsed_body {m : Handshake} {cv : CertificateVerify}
    (ok : ParsedSignature m cv) :
    m.body.items = [hi cv.algorithm.toNat,lo cv.algorithm.toNat,
      hi cv.signature.items.length,lo cv.signature.items.length] ++ cv.signature.items := by
  obtain ⟨rest,h,k⟩ := ok
  have a : decode m.body.items = some (cv.algorithm,rest) := by
    unfold decodeField at h
    cases eq : decode (α := SignatureScheme) m.body.items <;> rw [eq] at h
    · contradiction
    exact congrArg some (Except.ok.inj h)
  have b : Codec.decodeExact rest = some cv.signature := by
    unfold decodeWhole at k
    cases eq : Codec.decodeExact (α := Vec UInt8 0 (2^16-1)) rest <;> rw [eq] at k
    · contradiction
    exact congrArg some (Except.ok.inj k)
  rw [← (LawfulCodec.decode_eq_some_iff _ _ _).mp a,
    ← (LawfulCodec.decodeExact_eq_some_iff _ _).mp b,Framing.encode16,vector_bytes]
  rfl

@[expose] public def preceding (b : Wire) : Bytes :=
  Wire.bytes b.extensions.toHandshake ++
  (b.request.toList.flatMap fun m => Wire.bytes m.toHandshake) ++
  Wire.bytes b.certificate.toHandshake

@[expose] public def header (alg : SignatureScheme) (n : Nat) : Bytes :=
  [HandshakeType.certificate_verify, UInt8.ofNat ((n+4) / 65536),
    hi (n+4),lo (n+4),hi alg.toNat,lo alg.toNat,hi n,lo n]

/-- At any absolute offset, including offsets crossing record boundaries. -/
@[expose] public def At (raw : Bytes) (offset : Nat) (m : Oracle.Move) : Prop :=
  ∃ (alg : SignatureScheme) (pre post : Bytes), scheme m.tag = some alg ∧
    pre.length = offset ∧ raw = pre ++ (header alg m.right.length ++ m.right ++ post)

public theorem captured {r : Recorder} {addr : Vector UInt8 4} {x : Sample}
    {v : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    {m : Oracle.Move} {p : PublicInput}
    (cap : Captured r addr x v last t b w) (copy : Copies p w m) :
    At b.encryptedFlight (preceding b).length m := by
  obtain ⟨cv,parsed,_⟩ := accepts_of_evidence cap.2.2.2.2.2.2.2
  obtain ⟨tag,right⟩ := copy.2.2 cv parsed
  have wire := cap.2.2.2.2.1
  have checks := cap.2.2.2.2.2.2.1
  have same := (Recorder.same_messages wire checks).2.1
  refine ⟨cv.algorithm,preceding b,Wire.bytes b.finished.toHandshake,?_,rfl,?_⟩
  · rw [tag]; exact captured_tag cap parsed
  have kind : w.signature.toHandshake.msg_type = HandshakeType.certificate_verify := checks.2.1
  change preceding b ++ Wire.bytes b.signature.toHandshake ++ Wire.bytes b.finished.toHandshake = _
  rw [List.append_assoc,←same,Wire.bytes,kind,Wire.frame,parsed_body parsed,right]
  simp only [List.length_append,List.length_cons,List.length_nil,show 0+1+1+1+1=4 by rfl,
    Nat.add_comm 4 cv.signature.items.length]
  rfl

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
