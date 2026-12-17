module

public import TlsAuthentication.Targets
public import TlsAuthentication.Foundations.Oracle
public import MlKem
public import X25519MlKem768
public import tls.KeySchedule
public import tls.Records.Protection
public import Hmac
import all tls.KeySchedule
import all tls.Wire
import all MlKem
import all Notation
import all tls.Records.Protection
import all HashFunction

/-!
# Key exchange, key schedule, Finished and record games

Every game uses the pinned protocol algorithms. The only query interface in these
experiments is the indicated primitive oracle. No acceptance, peer, transcript
agreement or TLS authentication predicate enters the games.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Oracle Spec.TlsConn Spec.Tlsext Spec.Tls13

namespace Channel

/-- The offered cipher suites in the pinned client. -/
public def Offered (s : Suite) : Prop :=
  s = aes128GcmSha256 ∨ s = aes256GcmSha384 ∨ s = chacha20Poly1305Sha256

@[expose] public def clientWidth (group : NamedGroup) : Nat :=
  if group = NamedGroup.X25519MLKEM768 then 96 else 32

@[expose] public def serverWidth (group : NamedGroup) : Nat :=
  if group = NamedGroup.X25519MLKEM768 then 64 else 32

@[expose] public def fixed (n : Nat) (bs : Bytes) : Option (Vector UInt8 n) :=
  if h : bs.length = n then some ⟨bs.toArray, by simpa using h⟩ else none

/-- The first share consumes an X25519 scalar, or d, z and a scalar in that order. -/
@[expose] public def clientExchange (group : NamedGroup) (coins : Bytes) :
    Option (Bytes × PrivateKey) := do
  if group = NamedGroup.x25519 then
    let a ← fixed 32 coins
    return ((Spec.X25519.publicKey a).toList, .x25519 a)
  else if group = NamedGroup.X25519MLKEM768 then
    let d ← fixed 32 (coins.take 32)
    let z ← fixed 32 ((coins.drop 32).take 32)
    let a ← fixed 32 (coins.drop 64)
    let (share, dk) ← Spec.X25519MlKem768.clientKeyGen d z a
    return (share.toList, .x25519MlKem768 dk a)
  else none

open Spec.Fips203 Spec.Notation in
/-- Same encapsulation as spec/key-exchange/mlkem/MlKemTheorems.lean lines 39–59.
This bridge uses the public primitives without importing the upstream test suite.
To check definitional equality, import all MlKemTheorems and this module, then use
`example : Channel.encapsulate = Spec.Fips203.Encaps := rfl` in this namespace. -/
@[expose] public def encapsulate (p : ParameterSet) (input : Bytes) (m : Vector UInt8 32) :
    Option (Vector UInt8 32 × Vector UInt8 (ciphertextLength p)) := do
  let checked := if h : input.length = ekLength p then
      let ek : Vector UInt8 (ekLength p) := ⟨input.toArray, by simpa using h⟩
      let t := subarray ek 0 (384 * p.k) (by unfold ekLength; omega)
      if flattenBlocks (((blocks t).map ByteDecode₁₂).map ByteEncode₁₂) = t then some ek else none
    else none
  let ek ← checked
  let (key, randomness) := G (m ‖ H ek)
  let ciphertext ← KPKE.Encrypt p ek m randomness
  return (key, ciphertext)

/-- The server uses one scalar for X25519. The hybrid draws m and the scalar,
returns the ciphertext before the X25519 share and combines secrets in that order. -/
@[expose] public def serverExchange (group : NamedGroup) (client coins : Bytes) :
    Option (Bytes × Bytes) := do
  if group = NamedGroup.x25519 then
    let b ← fixed 32 coins
    let peer ← fixed 32 client
    let k := Spec.X25519.sharedSecret b peer
    if Spec.X25519.isAllZero k then none
    else return ((Spec.X25519.publicKey b).toList, k.toList)
  else if group = NamedGroup.X25519MLKEM768 then
    let m ← fixed 32 (coins.take 32)
    let b ← fixed 32 (coins.drop 32)
    let n := Spec.Fips203.ekLength Spec.Fips203.ML_KEM_768
    let peer ← fixed 32 (client.drop n)
    let (kem, ciphertext) ← encapsulate Spec.Fips203.ML_KEM_768 (client.take n) m
    let k := Spec.X25519.sharedSecret b peer
    if Spec.X25519.isAllZero k then none
    else return (ciphertext.toList ++ (Spec.X25519.publicKey b).toList,
      (Spec.X25519MlKem768.sharedSecret kem k).toList)
  else none

/-- Honest shared-secret agreement is checked on both computations. Any
key-generation failure, all-zero result or decapsulation mismatch is charged. -/
@[expose] public def exchange (group : NamedGroup) (coins : Bytes) :
    Option (Bytes × Bytes × Bytes) := do
  let (client, sk) ← clientExchange group (coins.take (clientWidth group))
  let (server, raw) ← serverExchange group client (coins.drop (clientWidth group))
  let other ← sk.sharedSecret server
  if other = raw then return (client, server, raw) else none

/-- The real challenge is the pinned non-PSK extract, never the raw Montgomery
coordinate. The ideal challenge replaces just that digest by independent bytes.
A failed exchange produces the same public failure bit in both experiments. -/
@[expose] public def exchangeGuess (s : Suite) (group : NamedGroup) (p : Player)
    (ideal : Bool) (coins : Bytes) : Prop :=
  let n := clientWidth group + serverWidth group
  let start := match exchange group (coins.take n) with
    | none => [false]
    | some (client, server, raw) =>
      let real := handshakeSecret s (earlySecret s (zeroString s)) raw
      let key := if ideal then coins.drop n else real.toList
      [true] ++ Circuit.octets client ++ Circuit.octets server ++ Circuit.octets key
  guess (run p start (fun _ _ => ((), [])) ()).2

/-- An honest-share, single-test extracted-key game. Session guesses and
multi-user losses in a reduction are external to this single instance. -/
@[expose] public def ExtractedKey (l : Limits) (failure distinguish : Rat) : Prop :=
  ∀ s, Offered s → ∀ group ∈ supportedGroups,
    ∀ {Ω : Type} (law : Law Ω) (tape : Ω → Bytes),
      let n := clientWidth group + serverWidth group
      Uniform law tape (n + s.hash.L) →
      law.probability (fun ω => exchange group ((tape ω).take n) = none) ≤ failure ∧
      ∀ p, Eligible l p →
        Gap (law.probability (fun ω => exchangeGuess s group p false (tape ω)))
          (law.probability (fun ω => exchangeGuess s group p true (tape ω))) distinguish

/-- A public bridge to the client's internal HKDF-Expand-Label with the
"finished" label. The actual Finished MAC is HMAC keyed by this value. -/
public def finishKey (s : Suite) (traffic : s.hash.Digest) : Bytes :=
  (Spec.Tls13.finishedKey s traffic).toList

/-- A tag selects client handshake, server handshake, client application or
server application traffic. The input is a sequence of framed handshake bytes.
The secret itself stays hidden. Return only the child keys and IV used by TLS. -/
@[expose] public def expanded (s : Suite) (hs : s.hash.Digest) (role : Nat)
    (messages : Bytes) : Bytes :=
  let traffic := match role with
    | 0 => clientHandshakeTrafficSecret s hs messages
    | 1 => serverHandshakeTrafficSecret s hs messages
    | 2 => clientApplicationTrafficSecret s (mainSecret s hs) messages
    | _ => serverApplicationTrafficSecret s (mainSecret s hs) messages
  (writeKey s traffic).toList ++ (writeIv s traffic).toList ++
    (if role < 2 then finishKey s traffic else [])

public structure Expansion where
  used : List ((Nat × Bytes) × Bytes) := []
  coins : Bytes

/-- The ideal table is indexed by the actual label and digest. Equal contexts
share a response, even if the two input transcripts collide. -/
@[expose] public def expandStep (s : Suite) (hs : s.hash.Digest) (ideal : Bool)
    (st : Expansion) (m : Move) : Expansion × Circuit.Bits :=
  let role := m.tag % 4
  let slot := (role, transcriptHash s m.left)
  match st.used.lookup slot with
  | some answer => (st, Circuit.octets answer)
  | none =>
    let width := s.keyLen + s.ivLen + (if role < 2 then s.hash.L else 0)
    let answer := if ideal then st.coins.take width else expanded s hs role m.left
    (⟨(slot, answer) :: st.used, st.coins.drop width⟩, Circuit.octets answer)

@[expose] public def expandGuess (s : Suite) (p : Player) (ideal : Bool) (coins : Bytes) : Prop :=
  match fixed s.hash.L (coins.take s.hash.L) with
  | none => False
  | some hs =>
    guess (run p [] (expandStep s hs ideal) { coins := coins.drop s.hash.L }).2

/-- A tag oracle on hash-length messages under one independent Finished key.
The separate hash assumption accounts for distinct transcripts sharing a digest. -/
@[expose] public def tagStep (s : Suite) (key : Bytes) (asked : List Bytes)
    (m : Move) : List Bytes × Circuit.Bits :=
  if m.left.length = s.hash.L then
    (m.left :: asked, true :: Circuit.octets (Spec.Hmac.hmac s.hash key m.left).toList)
  else (asked, [false])

@[expose] public def tagForgery (s : Suite) (p : Player) (key : Bytes) : Prop :=
  let (asked, out) := run p [] (tagStep s key) []
  out.left.length = s.hash.L ∧ out.left ∉ asked ∧
    out.right = (Spec.Hmac.hmac s.hash key out.left).toList

/-- Per traffic key, the profile permits sixteen seals. This is a constraint
on one honest flight, independent of the size of the simulation circuit.
The network adversary remains free to send additional records. -/
@[expose] public def maxSeals : Nat := 16

/-- Each encryption consumes the next sequence number and stores the entire
returned record, including the authenticated header, under that number. -/
public structure Seals where
  next : Nat := 0
  sent : List (Nat × Bytes) := []

/-- Seal the five-byte associated data and remaining inner plaintext with the
actual AEAD and per-record nonce. This also permits adversarially chosen headers
and inner bytes, covering all valid encodings that the sender might generate. -/
public def sealPacket (s : Suite) (key iv : Bytes) (n : Nat) (packet : Bytes) : Option Bytes := do
  if h : 8 ≤ iv.length then
    if n < 2^64 - 1 ∧ 5 ≤ packet.length ∧ packet.length ≤ 5 + Spec.Tlsrecord.maxPlaintextLength + 1 then
      let nonce := Spec.Tlsrecord.perRecordNonce iv (UInt64.ofNat n) h
      let header := packet.take 5
      let ct ← Spec.Tlsrecord.aeadEncrypt s.aead key nonce header (packet.drop 5)
      return header ++ ct
    else none
  else none

/-- A successful opening counts even if the inner syntax is later rejected by TLS.
Checking the underlying tag includes adversarial records causing distinct TLS alerts. -/
public def authenticated (s : Suite) (key iv : Bytes) (n : Nat) (packet : Bytes) : Prop :=
  ∃ h : 8 ≤ iv.length, n < 2^64 - 1 ∧ 5 ≤ packet.length ∧
    packet.length ≤ 5 + Spec.Tlsrecord.maxCiphertextLength ∧
    (Spec.Tlsrecord.aeadDecrypt s.aead key
      (Spec.Tlsrecord.perRecordNonce iv (UInt64.ofNat n) h)
      (packet.take 5) (packet.drop 5)).isSome = true

/-- In a privacy game the left and right alternatives have identical headers
and lengths. In the integrity game only the left input is used. A rejected
query returns no ciphertext and cannot advance or reset the counter. -/
@[expose] public def sealStep (s : Suite) (key iv : Bytes) (side : Option Bool)
    (st : Seals) (m : Move) : Seals × Circuit.Bits :=
  let valid := side.isNone ||
    (m.left.length == m.right.length && m.left.take 5 == m.right.take 5)
  let packet := if side = some true then m.right else m.left
  if valid then
    match sealPacket s key iv st.next packet with
    | some ct => (⟨st.next + 1, (st.next, ct) :: st.sent⟩, true :: Circuit.octets ct)
    | none => (st, [false])
  else (st, [false])

@[expose] public def recordGuess (s : Suite) (p : Player) (side : Bool) (coins : Bytes) : Prop :=
  let key := coins.take s.keyLen
  let iv := coins.drop s.keyLen
  guess (run p [] (sealStep s key iv (some side)) {}).2

/-- The final move chooses a sequence number and a complete protected record.
An exact replay under its old nonce does not count. A new tag-valid ciphertext
at an already used number, or an old ciphertext at a new number, does count. -/
@[expose] public def recordForgery (s : Suite) (p : Player) (coins : Bytes) : Prop :=
  let key := coins.take s.keyLen
  let iv := coins.drop s.keyLen
  let (st, out) := run p [] (sealStep s key iv none) {}
  (out.index, out.left) ∉ st.sent ∧ authenticated s key iv out.index out.left

end Channel

open Channel

/-- A per-challenge bound covering both disagreement and extracted-key secrecy. -/
@[expose] public def KeyExchangeSecurity (l : Limits) (epsilon : Rat) : Prop :=
  ∃ failure distinguish : Rat, 0 ≤ failure ∧ 0 ≤ distinguish ∧
    failure + distinguish ≤ epsilon ∧ ExtractedKey l failure distinguish

/-- Joint pseudorandomness of the labeled TLS traffic expansions from a uniform
handshake secret. One fresh output block per query suffices even on a new slot. -/
@[expose] public def KeyScheduleSecurity (l : Limits) (epsilon : Rat) : Prop :=
  0 ≤ epsilon ∧ ∀ s, Offered s → ∀ {Ω : Type} (law : Law Ω) (tape : Ω → Bytes),
    Uniform law tape (s.hash.L + l.rounds * (s.keyLen + s.ivLen + s.hash.L)) →
    ∀ p, Eligible l p →
      Gap (law.probability (fun ω => expandGuess s p false (tape ω)))
        (law.probability (fun ω => expandGuess s p true (tape ω))) epsilon

/-- One fresh HMAC forgery under a uniform digest-length key, with tagging access. -/
@[expose] public def FinishedSecurity (l : Limits) (epsilon : Rat) : Prop :=
  0 ≤ epsilon ∧ ∀ s, Offered s → ∀ {Ω : Type} (law : Law Ω) (tape : Ω → Bytes),
    Uniform law tape s.hash.L → ∀ p, Eligible l p →
      law.probability (fun ω => tagForgery s p (tape ω)) ≤ epsilon

/-- Stateful left/right privacy and one fresh-ciphertext integrity test under
an independent uniform write key and IV. The reductions must account for the
number of directions, users, epochs, and verification attempts. -/
@[expose] public def RecordSecurity (l : Limits) (epsilon : Rat) : Prop :=
  ∃ privacy integrity : Rat, 0 ≤ privacy ∧ 0 ≤ integrity ∧ privacy + integrity ≤ epsilon ∧
    ∀ s, Offered s → ∀ {Ω : Type} (law : Law Ω) (tape : Ω → Bytes),
      Uniform law tape (s.keyLen + s.ivLen) → ∀ p, Eligible l p →
        Gap (law.probability (fun ω => recordGuess s p false (tape ω)))
          (law.probability (fun ω => recordGuess s p true (tape ω))) privacy ∧
        law.probability (fun ω => recordForgery s p (tape ω)) ≤ integrity

end TlsAuthentication.Foundations
