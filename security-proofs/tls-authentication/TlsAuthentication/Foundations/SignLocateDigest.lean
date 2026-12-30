module

public import TlsAuthentication.Foundations.SignLocateFinished
public import TlsAuthentication.Foundations.SignedAgreementAll
import all TlsAuthentication.Foundations.SignedAgreementAll
import all TlsAuthentication.Foundations.SignLocateFinished
import all TlsAuthentication.Foundations.CapturePrefix
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.SignatureBound
import all TlsAuthentication.Handshake
import all TlsAuthentication.Obligations
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.KeySchedule
import all tls.Wire

/-!
# Reconstructing the terminal digest from the wire

The width flag selects the hash in both the synthetic retry message
and the final digest. Include the final ServerHello precisely when the
client did. No binding check is assumed on the sentinel path.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Composition Experiment Online Spec.TlsConn Spec.Tls13

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

@[expose] public def wireDigestAt (b : Wire) (wide : Bool) (prefixBytes : Bytes) : Bytes :=
  let suite := if wide then aes256GcmSha384 else aes128GcmSha256
  let hello := Recorder.offeredBytes b suite ++
    (if b.sentinel then [] else Wire.bytes b.serverHello.toHandshake)
  transcriptHash suite (hello ++ prefixBytes)

@[expose] public def wireDigest (b : Wire) (wide : Bool) : Bytes :=
  wireDigestAt b wide (preceding b)

private theorem hash_eq {s t : Suite} (same : s.hash = t.hash) (bs : Bytes) :
    transcriptHash s bs = transcriptHash t bs := by
  rw [transcriptHash,transcriptHash,same]

private theorem offered_eq {s t : Suite} (same : s.hash = t.hash) (b : Wire) :
    Recorder.offeredBytes b s = Recorder.offeredBytes b t := by
  unfold Recorder.offeredBytes
  cases b.retry with
  | none => rfl
  | some pair => simp only [hash_eq same]

private theorem digest_bytes {s : Suite} {wide : Bool} (b : Wire)
    (same : s.hash = (if wide then aes256GcmSha384 else aes128GcmSha256).hash) :
    transcriptHash s (actualThrough b s) = wireDigest b wide := by
  rw [hash_eq same,actualThrough,offered_eq same]
  simp only [wireDigest,wireDigestAt,preceding,List.append_assoc]

private theorem signed_drop (w : Flight) :
    (signedBytes w).drop 98 = transcriptHash w.before.suite w.certified.transcript := by
  let pre := List.replicate 64 (0x20 : UInt8) ++
    "TLS 1.3, server CertificateVerify".toUTF8.toList ++ [0]
  have n : pre.length = 98 := by
    unfold pre
    rw [List.length_append,List.length_append,List.length_replicate,
      show "TLS 1.3, server CertificateVerify".toUTF8.toList.length = 33 by decide +kernel]
    rfl
  exact List.drop_left' n

public theorem digest_eq (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    (needed a.val.length u).left.drop 98 =
      wireDigest (stream u) ((needed a.val.length u).left.length == 146) := by
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := u.property.2
  have trace : Recorded d plan a z u.val x w := ⟨u.property.1,fixed,run,yes,last,t,b,cap⟩
  have copy : Copies (d.publicInput u.val) w (needed a.val.length u) := by
    rw [needed,live,Synthesis.tape_eq _ u.property.2 run]
    exact policy_final env trace allow
  rw [copy.2.1,stream_eq u run cap,signed_drop,cap.through,signed_width]
  apply digest_bytes
  rcases Origins.captured_digest cap with eq | eq <;> rw [eq] <;> rfl

public theorem raw_prefix (u : Supported d plan q a z) :
    (raw u).take (offset u) = preceding (stream u) := by
  let b := stream u
  change (preceding b ++ Wire.bytes b.signature.toHandshake ++ Wire.bytes b.finished.toHandshake).take
    (preceding b).length = _
  rw [List.append_assoc,List.take_left]

public theorem digest_at (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    (needed a.val.length u).left.drop 98 =
      wireDigestAt (stream u) ((needed a.val.length u).left.length == 146)
        ((raw u).take (offset u)) := by
  rw [raw_prefix]
  exact digest_eq env u

/-- The signature length and decrypted stream suffice to select the hash. -/
public theorem digest_from_flag (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    (needed a.val.length u).left.drop 98 =
      wireDigestAt (stream u)
        (((raw u)[offset u + (needed a.val.length u).right.length + 11]?.getD 0).toNat.testBit 4)
        ((raw u).take (offset u)) := by
  rw [(finished_flag env u).2]
  exact digest_at env u

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
