module

public import TlsAuthentication.Foundations.Oracle
public import tls.Messages.Validation
public import tls.KeySchedule
import all tls.KeySchedule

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

/-- The output must verify under a published, uncompromised key. A message
previously signed under that key is old even if the scheme or signature changes. -/
@[expose] public def Win {S : Type} (server : Server S) (s : S) (p : PublicInput)
    (coins : Nat → Bytes) (slots : Nat) (player : Oracle.Player) : Prop :=
  let (st, m) := Oracle.run player (Circuit.initialBits p) (query server s p coins slots) {}
  ∃ d alg, p.directory[m.index]? = some d ∧ scheme m.tag = some alg ∧
    d.key ∉ st.revealed ∧ (d.key, m.left) ∉ st.signed ∧
    Spec.TlsClient.verifySignature d.key alg m.left m.right = true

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
