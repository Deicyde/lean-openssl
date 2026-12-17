module

public import TlsAuthentication.Execution
public import tls.Messages.Authentication
import all tls.Messages.Authentication
import all tls.Messages.Validation
import all tls.Messages.Extensions
import all tls.ClientComp
import all tls.Wire.Presentation

/-!
# CertificateVerify acceptance

This step connects the handshake handler to the signature primitive. The transcript used for
verification ends immediately before CertificateVerify. Only a successful check appends it.
-/

namespace TlsAuthentication

open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

/-- The exact checker used by the client, including its ECDSA randomness source. -/
public def checkCertificateVerify (s : Session) (key : Spec.Keys.PublicKey)
    (cv : CertificateVerify) : ClientComp Bool :=
  certificateVerifyIsValidWith certificateDraws.verifyEcdsa (offeredSignatureAlgorithms s.offer)
    key (Spec.Tls13.transcriptHash s.suite s.transcript) cv

/-- Parsing follows the handler's two decoding steps and consumes the entire body. -/
public def ParsedSignature (msg : Handshake) (cv : CertificateVerify) : Prop :=
  ∃ rest, decodeField SignatureScheme msg.body.items = .ok (cv.algorithm, rest) ∧
    decodeWhole opaque<0..2^16-1> rest = .ok cv.signature

namespace Runs

variable {s after : Session} {key : Spec.Keys.PublicKey} {msg : Handshake} {xs ys : Trace}

private theorem check_success {ok : Bool} {err : AlertDescription} {u : Unit}
    (h : Runs (liftM (check ok err) : ClientComp Unit) xs u ys) :
    ok = true ∧ xs = ys := by
  obtain ⟨e, heq⟩ := lift_iff.mp h
  refine ⟨?_, heq⟩
  cases ok with
  | false => simp [check] at e
  | true => rfl

/-- Success implies actual verification under the same key on the pre-message transcript.
Any trace consumed here belongs to the verifier itself, since parsing consumes no actions. -/
public theorem signature_checked (h : Runs (verifyServerSignature s key msg) xs after ys) :
    after = s.record msg ∧ ∃ cv : CertificateVerify,
      ParsedSignature msg cv ∧
      schemeIsLegalInCertificateVerify cv.algorithm = true ∧
      (offeredSignatureAlgorithms s.offer).contains cv.algorithm = true ∧
      Runs (checkCertificateVerify s key cv) xs true ys := by
  unfold verifyServerSignature at h
  obtain ⟨⟨scheme, rest⟩, _, hAlg, h⟩ := bind_iff.mp h
  obtain ⟨eAlg, rfl⟩ := lift_iff.mp hAlg
  obtain ⟨_, _, hLegal, h⟩ := bind_iff.mp h
  obtain ⟨eLegal, rfl⟩ := check_success hLegal
  obtain ⟨_, _, hOffered, h⟩ := bind_iff.mp h
  obtain ⟨eOffered, rfl⟩ := check_success hOffered
  obtain ⟨sig, _, hSig, h⟩ := bind_iff.mp h
  obtain ⟨eSig, rfl⟩ := lift_iff.mp hSig
  obtain ⟨ok, _, hVerify, h⟩ := bind_iff.mp h
  obtain ⟨_, _, hCheck, h⟩ := bind_iff.mp h
  obtain ⟨rfl, rfl⟩ := check_success hCheck
  obtain ⟨heq, rfl⟩ := pure_iff.mp h
  simp only [Bool.and_eq_true] at eLegal
  exact ⟨heq.symm, ⟨scheme, sig⟩, ⟨rest, eAlg, eSig⟩, eLegal.1, eOffered, hVerify⟩

/-- In the RSA branch the check is deterministic. Its message is the server context and
transcript digest, and its salt length is the signature hash's output length. -/
public theorem rsa_signature_checked {n e : List UInt8}
    (h : Runs (verifyServerSignature s (.rsa n e) msg) xs after ys) :
    after = s.record msg ∧ xs = ys ∧ ∃ (cv : CertificateVerify) (d : Spec.Sha2.Variant),
      ParsedSignature msg cv ∧
      (offeredSignatureAlgorithms s.offer).contains cv.algorithm = true ∧
      rsaPssRsaeSchemes.lookup cv.algorithm = some d ∧
      let H := Spec.Sha2.hashFunction d
      Spec.RsaVerify.pssVerify H (Spec.Modarith.os2ip n) (Spec.Modarith.os2ip e)
        (signedContent (Spec.Tls13.transcriptHash s.suite s.transcript)) cv.signature.items H.L =
          true := by
  obtain ⟨heq, cv, hp, _, offered, hv⟩ := signature_checked h
  unfold checkCertificateVerify certificateVerifyIsValidWith at hv
  simp only [offered, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
  unfold Spec.TlsClient.verifySignatureWith at hv
  cases hd : rsaPssRsaeSchemes.lookup cv.algorithm with
  | none =>
    simp only [hd] at hv
    have hfalse : false = true := (pure_iff.mp hv).1
    cases hfalse
  | some d =>
    simp only [hd] at hv
    obtain ⟨hPss, hTrace⟩ := pure_iff.mp hv
    exact ⟨heq, hTrace, cv, d, hp, offered, hd, hPss⟩

end Runs
end TlsAuthentication
