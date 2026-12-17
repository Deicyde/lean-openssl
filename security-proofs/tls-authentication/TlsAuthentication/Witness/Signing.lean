module

public import TlsAuthentication.Foundations.Signatures
public import Ed25519Theorems
import all TlsAuthentication.Foundations.Signatures
import all tls.Messages.Validation
import all tls.Wire.Presentation
import all tls.ClientComp

/-!
# A concrete Ed25519 service credential

The private encoding is an exact 32-byte Ed25519 seed. The service signs
deterministically and requires an empty signing tape. Correctness below
uses the same public-key constructor, signature algorithm and TLS routines
as the upstream specification. It makes no unforgeability claim.
-/

namespace TlsAuthentication.Witness
open Targets Foundations Spec.Tlsext Spec.TlsClient

@[expose] public def seedVector (sk : Bytes) (h : sk.length = 32) : Vector UInt8 32 :=
  ⟨sk.toArray, by simpa using h⟩

@[expose] public def publicKey (sk : Bytes) : Option Key :=
  if h : sk.length = 32 then some (.ed25519 (Spec.Ed25519.publicKey (seedVector sk h)))
  else none

@[expose] public def sign (sk : Bytes) (alg : SignatureScheme) (msg coins : Bytes) :
    Option Bytes :=
  if h : sk.length = 32 then
    if alg = SignatureScheme.ed25519 ∧ coins = [] then
      some (Spec.Ed25519.signature (seedVector sk h) msg).toList
    else none
  else none

/-- One credential. Lookup compares only the two Ed25519 public encodings. -/
@[expose] public def credential (seed : Bytes) (key : Key) : Option Bytes :=
  match publicKey seed, key with
  | some (.ed25519 actual), .ed25519 requested =>
    if actual = requested then some seed else none
  | _, _ => none

variable {sk seed msg coins sig : Bytes} {key : Key} {alg : SignatureScheme}

public theorem credential_publicKey (h : credential seed key = some sk) :
    publicKey sk = some key := by
  unfold credential at h
  split at h
  · rename_i actual requested eq
    split at h
    · rename_i same
      cases Option.some.inj h
      rw [← same]
      exact eq
    · contradiction
  · contradiction

public theorem credential_found (hk : publicKey sk = some key) :
    credential sk key = some sk := by
  unfold publicKey at hk
  split at hk
  · cases Option.some.inj hk
    unfold credential publicKey
    rename_i len
    simp only [dite_eq_left len, ↓reduceIte]
  · contradiction

public theorem sign_exists (h : sk.length = 32) (m : Bytes) :
    ∃ k out, publicKey sk = some k ∧ credential sk k = some sk ∧
      sign sk SignatureScheme.ed25519 m [] = some out := by
  have hk : publicKey sk = some (.ed25519 (Spec.Ed25519.publicKey (seedVector sk h))) :=
    dite_eq_left h
  refine ⟨_, (Spec.Ed25519.signature (seedVector sk h) m).toList, hk, credential_found hk, ?_⟩
  simp only [sign, dite_eq_left h, and_self, ↓reduceIte]

/-- A successful signing result pins the key width, scheme and empty tape. -/
public theorem sign_spec (hs : sign sk alg msg coins = some sig) :
    ∃ h : sk.length = 32, alg = SignatureScheme.ed25519 ∧ coins = [] ∧
      sig = (Spec.Ed25519.signature (seedVector sk h) msg).toList := by
  unfold sign at hs
  split at hs
  · rename_i len
    split at hs
    · rename_i ok
      exact ⟨len, ok.1, ok.2, (Option.some.inj hs).symm⟩
    · contradiction
  · contradiction

private theorem reconstruct (v : Vector UInt8 64) (h : v.toList.toArray.size = 64) :
    (⟨v.toList.toArray, h⟩ : Vector UInt8 64) = v := by
  apply Vector.toList_inj.mp
  simp

/-- The Ed25519 branch of the actual TLS checker needs no ECDSA actions. -/
private theorem tls_verify {M : Type → Type} [Monad M] (ecdsa : Spec.Ecdsa.Verifier M)
    (k : Vector UInt8 32) (m : Bytes) :
    verifySignatureWith ecdsa (.ed25519 (Spec.Ed25519.publicKey k))
      SignatureScheme.ed25519 m (Spec.Ed25519.signature k m).toList = pure true := by
  simp only [verifySignatureWith, beq_self_eq_true, Bool.true_and, Vector.length_toList,
    ↓reduceDIte, reconstruct, Spec.Ed25519.signatureIsValid_signature]

public theorem sign_valid (hk : publicKey sk = some key)
    (hs : sign sk alg msg coins = some sig) :
    sig.length = 64 ∧ verifySignature key alg msg sig = true := by
  obtain ⟨len, rfl, rfl, rfl⟩ := sign_spec hs
  rw [publicKey, dite_eq_left len] at hk
  cases Option.some.inj hk
  exact ⟨Vector.length_toList, tls_verify (M := Id) Spec.Ecdsa.verifyDer _ _⟩

public theorem sign_valid_draws (hk : publicKey sk = some key)
    (hs : sign sk alg msg coins = some sig) (xs : Trace) :
    Runs (Signatures.verifyWithDraws key alg msg sig) xs true xs := by
  obtain ⟨len, rfl, rfl, rfl⟩ := sign_spec hs
  rw [publicKey, dite_eq_left len] at hk
  cases Option.some.inj hk
  rw [Signatures.verifyWithDraws, tls_verify]
  exact .done

/-- Package the service output into the exact CertificateVerify type. Both
the standard checker and the client checker accept the context-bound signature
when the scheme was offered. The latter leaves every action trace intact. -/
public theorem sign_certificate {offered : List SignatureScheme} {digest : Bytes}
    (hk : publicKey sk = some key)
    (hs : sign sk alg (signedContent digest) coins = some sig)
    (allowed : offered.contains alg = true) :
    ∃ cv : CertificateVerify, cv.algorithm = alg ∧ cv.signature.items = sig ∧
      sig.length < 2^16 ∧ certificateVerifyIsValid offered key digest cv = true ∧
      ∀ xs : Trace, Runs (certificateVerifyIsValidWith pathDraws.verifyEcdsa
        offered key digest cv) xs true xs := by
  obtain ⟨len, ok⟩ := sign_valid hk hs
  have limit : sig.length < 2^16 := by omega
  let cv : CertificateVerify := ⟨alg, opaqueOf sig ⟨Nat.zero_le _, by omega⟩⟩
  refine ⟨cv, rfl, rfl, limit, ?_, ?_⟩
  · unfold certificateVerifyIsValid certificateVerifyIsValidWith
    simp only [cv, allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ok
  · intro xs
    unfold certificateVerifyIsValidWith
    simp only [cv, allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact sign_valid_draws hk hs xs

end TlsAuthentication.Witness
