module

public import TlsAuthentication.Foundations.Oracle
public import tls.Messages.Validation
public import tls.KeySchedule
import all tls.KeySchedule
import all tls.Messages.Validation
import all tls.Messages.Authentication
import all TlsAuthentication.Signature
import all TlsAuthentication.Certificate

/-! # Multi-key signatures with disclosure, and fresh-prefix transcript hashing -/

namespace TlsAuthentication.Foundations
open Targets Composition Spec.TlsConn Spec.Tlsext

namespace Signatures

/-- Only the six handshake schemes offered by the pinned client. PKCS #1 v1.5
is offered for certificates only. Tag 6 requests a credential and 7 is a no-op. -/
@[expose] public def scheme : Nat → Option SignatureScheme
  | 0 => some SignatureScheme.ecdsa_secp256r1_sha256
  | 1 => some SignatureScheme.ecdsa_secp384r1_sha384
  | 2 => some SignatureScheme.rsa_pss_rsae_sha256
  | 3 => some SignatureScheme.rsa_pss_rsae_sha384
  | 4 => some SignatureScheme.rsa_pss_rsae_sha512
  | 5 => some SignatureScheme.ed25519
  | _ => none

public structure State where
  count : Nat := 0
  signed : List (Key × Bytes) := []
  revealed : List Key := []

/-- Multi-user chosen-message game. Signing coins are consumed in query order.
All handles for one key share the same corruption and message history. A failed
request consumes coins but does not mark the message as signed. -/
@[expose] public def query {S : Type} (server : Server S) (s : S)
    (p : PublicInput) (coins : Nat → Bytes) (slots : Nat) (st : State)
    (m : Oracle.Move) : State × Circuit.Bits := Id.run do
  let some d := p.directory[m.index]? | return (st, [false])
  let some sk := server.credential s d.key | return (st, [false])
  if m.tag = 6 then
    return ({st with revealed := d.key :: st.revealed}, true :: Circuit.octets sk)
  let some alg := scheme m.tag | return (st, [false])
  if slots ≤ st.count then return (st, [false])
  let next := {st with count := st.count + 1}
  let some sig := server.sign sk alg m.left (coins st.count) | return (next, [false])
  return ({next with signed := (d.key, m.left) :: st.signed}, true :: Circuit.octets sig)

/-- A public name for the exact primitive verifier inside CertificateVerify.
The supplied message already includes the server context and transcript hash. -/
public def verifyWithDraws (key : Key) (alg : SignatureScheme) (msg sig : Bytes) :
    ClientComp Bool :=
  Spec.TlsClient.verifySignatureWith pathDraws.verifyEcdsa key alg msg sig

/-- Count either standard verification or any successful path of the pinned
draw-aware checker. The latter quantifies over all action replies, including
those that a particular DRBG may never produce. This deliberately stronger
primitive game needs no unproved equivalence between the two ECDSA routines. -/
@[expose] public def Accepts (key : Key) (alg : SignatureScheme) (msg sig : Bytes) : Prop :=
  Spec.TlsClient.verifySignature key alg msg sig = true ∨
    ∃ xs ys, Runs (verifyWithDraws key alg msg sig) xs true ys

public theorem accepts_of_draws {key : Key} {alg : SignatureScheme} {msg sig : Bytes}
    {xs ys : Trace} (ok : Runs (verifyWithDraws key alg msg sig) xs true ys) :
    Accepts key alg msg sig :=
  .inr ⟨xs, ys, ok⟩

open Spec.TlsClient in
/-- Extract the exact verified bytes from the real handler, without specializing
the scheme or replacing the draw-aware computation with a deterministic one. -/
public theorem accepts_of_handler {s after : Session} {key : Key} {msg : Handshake}
    {xs ys : Trace} (ok : Runs (verifyServerSignature s key msg) xs after ys) :
    ∃ cv : CertificateVerify, ParsedSignature msg cv ∧
      schemeIsLegalInCertificateVerify cv.algorithm = true ∧
      (offeredSignatureAlgorithms s.offer).contains cv.algorithm = true ∧
      Accepts key cv.algorithm (signedContent (Spec.Tls13.transcriptHash s.suite s.transcript))
        cv.signature.items := by
  obtain ⟨_, cv, parsed, legal, offered, checked⟩ := ok.signature_checked
  refine ⟨cv, parsed, legal, offered, ?_⟩
  unfold checkCertificateVerify certificateVerifyIsValidWith at checked
  simp only [offered, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at checked
  exact accepts_of_draws (xs := xs) (ys := ys) checked

open Spec.TlsClient in
/-- The message extracted from a captured flight is the exact message used by
the new-message predicate. No binding assumption is needed at this point. -/
public theorem accepts_of_evidence {cfg : Config} {last : Spec.TlsConn.State} {w : Flight}
    (evidence : Experiment.Evidence cfg last w) :
    ∃ cv : CertificateVerify, ParsedSignature w.signature.toHandshake cv ∧
      schemeIsLegalInCertificateVerify cv.algorithm = true ∧
      (offeredSignatureAlgorithms w.certified.offer).contains cv.algorithm = true ∧
      Accepts w.key cv.algorithm (Experiment.signedBytes w) cv.signature.items := by
  obtain ⟨_, _, checked⟩ := evidence.flight
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ok⟩ := checked
  exact accepts_of_handler ok

/-- The output must verify under a published, uncompromised key. A message
previously signed under that key is old even if the scheme or signature changes. -/
@[expose] public def Win {S : Type} (server : Server S) (s : S) (p : PublicInput)
    (coins : Nat → Bytes) (slots : Nat) (player : Oracle.Player) : Prop :=
  let (st, m) := Oracle.run player (Circuit.initialBits p) (query server s p coins slots) {}
  ∃ d alg, p.directory[m.index]? = some d ∧ scheme m.tag = some alg ∧
    d.key ∉ st.revealed ∧ (d.key, m.left) ∉ st.signed ∧
    Accepts d.key alg m.left m.right

end Signatures

/-- Security of the *actual* distribution of service keys, including public
certificates and correlated auxiliary input. Nothing is conditioned on TLS success.
The challenger uses exactly the sign function and distribution in the service. -/
@[expose] public def SignatureSecurity {Ω S A : Type} (g : Game Ω S A)
    (signCoins : S → Nat → Bytes) (slots : Nat) (l : Limits) (epsilon : Rat) : Prop :=
  ∀ player, Oracle.Eligible l player →
    g.law.probability (fun ω =>
      Signatures.Win g.server (g.initial ω) (g.publicInput ω)
        (signCoins (g.initial ω)) slots player) ≤ epsilon

namespace TranscriptHash

/-- With a fixed, unkeyed hash and nonuniform circuits an arbitrary collision
could be hard-coded. Require the challenged random in the first ClientHello,
immediately after its four-byte header and two-byte legacy version. -/
@[expose] public def HasRandom (nonce ch : Bytes) : Prop :=
  ch.head? = some HandshakeType.client_hello ∧ (ch.drop 6).take 32 = nonce

/-- The last query supplies the original ClientHello for the retry case.
The final output supplies both candidate hash inputs. No TLS verifier is run. -/
@[expose] public def Win (nonce : Bytes) (player : Oracle.Player) : Prop :=
  let (ch, m) := Oracle.run player (Circuit.octets nonce) (fun _ q => (q.left, [])) []
  ∃ suite ∈ [Spec.Tls13.aes128GcmSha256, Spec.Tls13.aes256GcmSha384],
    m.left ≠ m.right ∧
    Spec.Tls13.transcriptHash suite m.left = Spec.Tls13.transcriptHash suite m.right ∧
    (HasRandom nonce m.left ∨ (HasRandom nonce ch ∧
      Wire.frame 254 (Spec.Tls13.transcriptHash suite ch) <+: m.left))

end TranscriptHash

/-- Collision resistance for either transcript digest under an independently
uniform 32-byte challenge. ChaCha20-Poly1305 uses the same SHA-256 transcript
digest as AES-128-GCM. This is a fresh-prefix assumption, not a random oracle. -/
@[expose] public def TranscriptHashSecurity (l : Limits) (epsilon : Rat) : Prop :=
  ∀ (Ω : Type) (law : Law Ω) (nonce : Ω → Bytes), Oracle.Uniform law nonce 32 →
    ∀ player, Oracle.Eligible l player →
      law.probability (fun ω => TranscriptHash.Win (nonce ω) player) ≤ epsilon

end TlsAuthentication.Foundations
