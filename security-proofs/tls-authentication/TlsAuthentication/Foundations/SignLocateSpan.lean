module

public import TlsAuthentication.Foundations.SignLocateBody
public import TlsAuthentication.Foundations.SignLocateResult
import all TlsAuthentication.Foundations.SignPacketOffset
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Signature
import all TlsAuthentication.Handshake
import all TlsAuthentication.Finished
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.KeySchedule
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Address range of a captured server flight

Only the first three frames may approach the full 24-bit length.
The signature passed verification and the Finished body has the
negotiated digest length. Both bounds follow from the capture itself.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Targets.Recorder Circuit Composition Experiment Online
open Spec.TlsClient Spec.TlsConn Spec.Tlsext Spec.Tls13

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {q : Resources} {a : d.Attacker} {z : Advice d}

public theorem certificate_start (u : Supported d plan q a z) :
    front u + 4 = offset u - certificateLength u := by
  rw [offset_eq]
  omega

public theorem cert_body_bound (u : Supported d plan q a z) :
    (stream u).certificate.body.items.length < 2^24 :=
  certificate_bound u

private theorem trailer (v : Supported d plan q a z) :
    (Wire.bytes (stream v).signature.toHandshake).length ≤ 8 + 2048 ∧
    (Wire.bytes (stream v).finished.toHandshake).length ≤ 4 + 48 := by
  obtain ⟨b,x,last,t,w,done,cap⟩ := exists_stream v
  rw [stream_eq v done cap]
  obtain ⟨cv,parsed,_,_,accepted⟩ := accepts_of_evidence cap.2.2.2.2.2.2.2
  have checks := cap.2.2.2.2.2.2.1
  obtain ⟨_,same,finished⟩ := Recorder.same_messages cap.2.2.2.2.1 checks
  constructor
  · have len := Payload.accepts_length accepted
    rw [← same,Wire.bytes,Wire.frame,List.length_append,parsed_body parsed,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  have width : b.finished.body.items.length = w.before.suite.hash.L := by
    rw [← finished,checks.2.2.2.2.1,expectedFinished,Vector.length_toList]
    rfl
  rw [Wire.bytes,Wire.frame,List.length_append]
  change 4 + b.finished.body.items.length ≤ _
  rw [width]
  rcases Origins.captured_digest cap with eq | eq <;> rw [eq] <;> decide +kernel

public theorem raw_bound_26 (v : Supported d plan q a z) : (raw v).length ≤ 2^26 := by
  have first := frame_bound (stream v).extensions.toHandshake
  have cert := frame_bound (stream v).certificate.toHandshake
  obtain ⟨sig,fin⟩ := trailer v
  unfold raw Wire.encryptedFlight
  cases (stream v).request with
  | none =>
    simp only [Option.toList_none,List.flatMap_nil,List.length_append,List.length_nil]
    omega
  | some req =>
    have second := frame_bound req.toHandshake
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_nil]
    omega

public theorem raw_bound (v : Supported d plan q a z) : (raw v).length ≤ 2^27 :=
  Nat.le_trans (raw_bound_26 v) (by decide)

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
