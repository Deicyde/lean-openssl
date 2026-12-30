module

public import TlsAuthentication.Foundations.SignPacketRead
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.SignaturePayload
import all TlsAuthentication.Foundations.SignatureBound
import all TlsAuthentication.Signature
import all TlsAuthentication.Handshake
import all TlsAuthentication.Finished
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.KeySchedule
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Recovering the signature digest width from the following Finished

The accepted Finished body is the verification vector for the same
negotiated hash that determines the CertificateVerify input. The low
length byte is 32 or 48, with bit four distinguishing the two sizes.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Targets.Recorder Circuit Composition Experiment Online
open Spec.TlsClient Spec.TlsConn Spec.Tlsext Spec.Tls13

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

private theorem signed_width (w : Flight) :
    (signedBytes w).length = 98 + w.before.suite.hash.L := by
  change (List.replicate 64 (0x20 : UInt8) ++
    "TLS 1.3, server CertificateVerify".toUTF8.toList ++ [0] ++
    transcriptHash w.before.suite w.certified.transcript).length = _
  rw [List.length_append,List.length_append,List.length_append,List.length_replicate,
    show "TLS 1.3, server CertificateVerify".toUTF8.toList.length = 33 by decide +kernel,
    transcriptHash,Vector.length_toList]
  rfl

private theorem captured_width {r : Recorder} {addr : Vector UInt8 4} {x : Sample}
    {v : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    {m : Oracle.Move} {p : PublicInput}
    (cap : Captured r addr x v last t b w) (copy : Copies p w m) :
    (Wire.bytes b.signature.toHandshake).length = 8 + m.right.length ∧
      (UInt8.ofNat b.finished.body.items.length).toNat.testBit 4 = (m.left.length == 146) := by
  obtain ⟨cv,parsed,_⟩ := accepts_of_evidence cap.2.2.2.2.2.2.2
  have checks := cap.2.2.2.2.2.2.1
  obtain ⟨_,same,finished⟩ := Recorder.same_messages cap.2.2.2.2.1 checks
  constructor
  · rw [← same,Wire.bytes,Wire.frame,List.length_append,parsed_body parsed,
      (copy.2.2 cv parsed).2,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  have width : b.finished.body.items.length = w.before.suite.hash.L := by
    rw [← finished,checks.2.2.2.2.1,expectedFinished,Vector.length_toList]
    rfl
  rw [width,copy.2.1,signed_width]
  rcases Origins.captured_digest cap with eq | eq <;> rw [eq] <;> rfl

public theorem finished_flag (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    offset u + (needed a.val.length u).right.length + 11 < (raw u).length ∧
    ((raw u)[offset u + (needed a.val.length u).right.length + 11]?.getD 0).toNat.testBit 4 =
      ((needed a.val.length u).left.length == 146) := by
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := u.property.2
  have trace : Recorded d plan a z u.val x w := ⟨u.property.1,fixed,run,yes,last,t,b,cap⟩
  have copy : Copies (d.publicInput u.val) w (needed a.val.length u) := by
    rw [needed,live,Synthesis.tape_eq _ u.property.2 run]
    exact policy_final env trace allow
  obtain ⟨length,flag⟩ := captured_width cap copy
  let pre := preceding b ++ Wire.bytes b.signature.toHandshake
  have data : raw u = pre ++ Wire.bytes b.finished.toHandshake := by
    rw [raw,stream_eq u run cap]
    rfl
  have index : offset u + (needed a.val.length u).right.length + 11 = pre.length + 3 := by
    rw [offset,stream_eq u run cap]
    unfold pre
    rw [List.length_append,length]
    omega
  rw [data,index,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  constructor
  · conv => rhs; rw [List.length_append]
    apply Nat.add_lt_add_left
    rw [Wire.bytes,Wire.frame,List.length_append]
    exact Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_right _ _)
  exact flag

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
