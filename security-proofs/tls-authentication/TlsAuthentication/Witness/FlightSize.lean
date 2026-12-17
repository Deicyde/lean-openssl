module

public import TlsAuthentication.Witness.Flight
public import TlsAuthentication.Witness.Progress
import all TlsAuthentication.Witness.Flight
import all TlsAuthentication.Foundations.RecordOpening
import all tls.Records.Protection
import all tls.Messages.Session
import all tls.Wire
import all tls.KeySchedule
import all AesModesGcmTheorems
import all AesModesGcm

/-!
# Width of a direct server flight

The plaintext ServerHello carries a five-byte record header. Each of the
four protected messages adds a five-byte header, one content-type byte and a
sixteen-byte GCM tag. The Ed25519 CertificateVerify and SHA-256 Finished
handshakes occupy 72 and 36 bytes. The variable part is exactly the three
public bodies of ServerHello, EncryptedExtensions and Certificate.
-/

namespace TlsAuthentication.Witness.Site.Direct
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsrecord

private theorem encrypted_size (key nonce ad plain enc : Bytes)
    (h : aeadEncrypt suite.aead key nonce ad plain = some enc) :
    enc.length = plain.length + 16 := by
  unfold aeadEncrypt at h
  cases hn : Codec.decodeExact (α := Vector UInt8 12) nonce with
  | none => simp [hn] at h
  | some n =>
    simp only [hn, Option.map_eq_some_iff] at h
    obtain ⟨k, _, rfl⟩ := h
    exact Spec.AesModes.aesGcmEncrypt_length (Nk := 4) k (by decide) _ _ _ _ (by decide)

private theorem packet_size (key iv msg packet : Bytes) (ivSize : 8 ≤ iv.length)
    (seq : UInt64)
    (h : protect suite key iv ivSize seq ContentType.handshake msg 0 = some packet) :
    packet.length = msg.length + 22 := by
  unfold protect at h
  repeat' first | split at h <;> try contradiction
  unfold sealRecord at h
  dsimp only at h
  split at h
  · contradiction
  · obtain ⟨enc, encrypted, rfl⟩ := Option.map_eq_some_iff.mp h
    have size := encrypted_size _ _ _ _ _ encrypted
    rw [List.length_append, Channel.header_width, size]
    unfold innerPlaintext
    rw [List.length_append, List.length_append, List.length_replicate]
    change 5 + (msg.length + 1 + 0 + 16) = _
    omega

private theorem sealed_size (secret : Secret) (alg : secret.suite = suite)
    (seq : Nat) (parts : List Bytes) (out : Bytes)
    (h : Service.sealRecords secret seq parts = some out) :
    out.length = (parts.map List.length).sum + 22 * parts.length := by
  induction parts generalizing seq out with
  | nil =>
    cases h
    rfl
  | cons x xs ih =>
    rw [Service.sealRecords] at h
    split at h
    · split at h
      · contradiction
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨first, hp, tail, ht, eq⟩ := h
        cases eq
        have len := ih _ _ ht
        rw [alg] at hp
        have size := packet_size _ _ _ _ _ _ hp
        rw [List.length_append, size, len, List.map_cons, List.sum_cons, List.length_cons]
        omega
    · contradiction


/-- The three variable public lengths plus the five headers, GCM overhead
and the fixed TLS signature and Finished messages. -/
@[expose] public def size (hello : Incoming) (d : Service.Draft) : Nat :=
  213 + hello.body.items.length + d.extensions.body.items.length + d.certificate.body.items.length

variable {issue : Issuer} {f : Front} {slot : Service.Slot} {d : Service.Draft}
  {offer : ClientHello} {client : KeyShareEntry} {hello : Incoming}
  {out shared reply : Bytes} {s : Site.State} {entries : History}

private theorem fin_size (s : Session) (alg : s.suite = suite) (fin : Incoming)
    (body : fin.body.items = expectedFinished s) :
    (Wire.bytes fin.toHandshake).length = 36 := by
  rw [bytes_length, body, finished_length, alg]
  rfl

/-- Read the width from an actual successful local Emit. -/
public theorem emitted_size (shape : Shape slot d) (len : out.length = 64)
    (sent : Service.Emit (server issue (responder f)) s 0 slot d offer hello suite
      shared [] out reply entries) :
    reply.length = size hello d := by
  obtain ⟨cv, sig, fin, enc, _, _, _, _, op, _, _, coded, _, _, body, _, sealed, msg, _⟩ := sent
  have lenCv : cv.signature.items.length = 64 := by
    change cv.signature.items = out at op
    rw [op, len]
  have sigSize : (Wire.bytes sig.toHandshake).length = 72 := by
    rw [bytes_length, ← coded, cvsize, lenCv]
  let b := Service.flight slot d hello sig fin
  let before := session offer shared b
  have fh := fin_size before rfl fin body
  have sigSmall : (Wire.bytes sig.toHandshake).length ≤ maxPlaintextLength := by
    rw [sigSize]; decide
  have finSmall : (Wire.bytes fin.toHandshake).length ≤ maxPlaintextLength := by
    rw [fh]; decide
  have he := sealed_size before.serverHandshakeSecret rfl 0
    ((Service.messages b).flatMap fragments) enc sealed
  have hm : Service.messages b =
      [Wire.bytes d.extensions.toHandshake, Wire.bytes d.certificate.toHandshake,
        Wire.bytes sig.toHandshake, Wire.bytes fin.toHandshake] := by
    unfold b Service.messages Service.flight
    rw [shape.noRequest]
    rfl
  rw [hm] at he
  simp only [List.flatMap_cons, List.flatMap_nil, one_fragment _ shape.sizeExt,
    one_fragment _ shape.sizeCert, one_fragment _ sigSmall, one_fragment _ finSmall,
    List.singleton_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, sigSize, fh] at he
  rw [msg, List.length_append, Service.clear, plain, List.length_append, he,
    bytes_length, bytes_length, bytes_length]
  unfold size
  simp only [List.length_cons, List.length_nil]
  omega

attribute [local irreducible] credential sign publicKey key secret Service.sealRecords
  Service.signingInput Spec.TlsClient.verifySignature Channel.serverExchange

/-- The non-sentinel success path has precisely the stated wire width. -/
public theorem respond_length (issue : Issuer) (f : Front) (s : Site.State) {share : Bytes}
    (shape : Shape slot d) (en : Service.Enrolled (profile issue s.seed) d)
    (parsed : Service.Selected slot d offer client)
    (success : Channel.serverExchange d.group client.key_exchange.items
      ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) = some (share, shared))
    (fresh : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList)
    (tag : (f.hello slot d (s.coins.val.take 32) share).msg_type = HandshakeType.server_hello)
    (ok : Service.Negotiated slot offer d.group (s.coins.val.take 32) share
      (f.hello slot d (s.coins.val.take 32) share) suite) :
    ((responder f).respond (secret s.seed) s.coins.val slot d).1.length =
      size (f.hello slot d (s.coins.val.take 32) share) d := by
  obtain ⟨sig, signed, he, _⟩ := responds issue f s shape en parsed success fresh tag ok
  simp only [server, Option.bind_eq_some_iff] at signed
  obtain ⟨sk, cred, hs⟩ := signed
  exact emitted_size shape (sign_valid (credential_publicKey cred) hs).1 he


/-- No private key, record, client, encryption or Finished is inspected to
check widths. Only the formatter for the three variable public bodies is used. -/
@[expose] public def Sizes (issue : Issuer) (f : Front) (width : Nat) : Prop :=
  ∀ seed : Bytes, seed.length = 64 → ∀ slot d, slot.consumed = false →
    f.select (profile issue seed) slot = some d →
    ∀ random share : Bytes, random.length = 32 → random ≠ helloRetryRequestRandom.toList →
      share.length = 32 → size (f.hello slot d random share) d = width

@[expose] public def pending (s : Spec.TlsConn.State) : Service.Slot :=
  { pending := s.transport.output }

private theorem response_eq (issue : Issuer) (f : Front) (ω : Tape) (s : Spec.TlsConn.State) :
    response issue (responder f) ω s =
      match f.select (profile issue ω.1.1) (pending s) with
      | none => []
      | some draft => ((responder f).respond (secret (initial ω.1).seed)
          (initial ω.1).coins.val (pending s) draft).1 := by
  unfold response
  rw [receive, ite_eq_left ⟨rfl, rfl⟩]
  change (match f.select (profile issue ω.1.1) (pending s) with
    | none => ({initial ω.1 with slot := pending s}, ([] : Bytes), ([] : History))
    | some d => ({initial ω.1 with slot := {consumed := true}},
      (responder f).respond (secret (initial ω.1).seed) (initial ω.1).coins.val (pending s) d)).2.1 = _
  cases f.select (profile issue ω.1.1) (pending s) <;> rfl

/-- A selected request and a successful exchange on its actual input,
without assuming that a byte has been emitted or that a client accepts. -/
@[expose] public def Active (issue : Issuer) (f : Front) (ω : Tape)
    (s : Spec.TlsConn.State) : Prop :=
  ∃ d, f.select (profile issue ω.1.1) (pending s) = some d ∧
    ∀ offer client, Service.Selected (pending s) d offer client →
      Channel.serverExchange d.group client.key_exchange.items
        ((ω.1.2.drop 32).take (Channel.serverWidth d.group)) ≠ none

/-- On this branch neither signing nor record construction can silently fail. -/
public theorem nonempty (issue : Issuer) (f : Front) (h : Ready issue f)
    (ω : Tape) (hw : law.support ω) (fresh : ¬ Reserved ω) (s : Spec.TlsConn.State)
    (active : Active issue f ω s) :
    response issue (responder f) ω s ≠ [] := by
  obtain ⟨draft, chosen, success⟩ := active
  obtain ⟨shape, en, offer, client, parsed, negotiation⟩ := h ω.1.1 _ draft rfl chosen
  have someExchange := success offer client parsed
  rw [← initial_coins ω hw] at someExchange
  obtain ⟨⟨share, shared⟩, exchanged⟩ := Option.ne_none_iff_exists'.mp someExchange
  have hlen : ((initial ω.1).coins.val.take 32).length = 32 := by
    rw [List.length_take, (initial ω.1).coins.property]
    rfl
  have notRetry : (initial ω.1).coins.val.take 32 ≠ helloRetryRequestRandom.toList := by
    rw [initial_coins ω hw]
    exact fresh
  obtain ⟨tag, ok⟩ := negotiation _ _ hlen notRetry (share_size shape.group exchanged)
  have len := respond_length issue f (initial ω.1) shape en parsed exchanged notRetry tag ok
  simp only [response_eq, chosen]
  intro empty
  rw [empty] at len
  unfold size at len
  simp only [List.length_nil] at len
  omega

/-- The exact public size criterion discharges the relay's length field.
This remains true for inputs on which the parser buffers, the exchange
fails, or the random equals the retry sentinel. -/
public theorem lengths (issue : Issuer) (f : Front) (width : Nat) (h : Ready issue f)
    (sizes : Sizes issue f width) :
    ∀ ω, law.support ω → ∀ s, Started issue ω s →
      response issue (responder f) ω s = [] ∨ (response issue (responder f) ω s).length = width := by
  intro ω hw s _
  rw [response_eq]
  cases chosen : f.select (profile issue ω.1.1) (pending s) with
  | none => exact .inl rfl
  | some draft =>
    obtain ⟨shape, en, offer, client, parsed, negotiation⟩ := h ω.1.1 _ draft rfl chosen
    have read := parsed.2.1
    have found := parsed.2.2.2.2.2.2.1
    cases success : Channel.serverExchange draft.group client.key_exchange.items
        (((initial ω.1).coins.val.drop 32).take (Channel.serverWidth draft.group)) with
    | none =>
      left
      simp only [responder, respond, read, found, success]
    | some pair =>
      obtain ⟨share, shared⟩ := pair
      by_cases retry : (initial ω.1).coins.val.take 32 = helloRetryRequestRandom.toList
      · left
        simp only [responder, respond, read, found, success, retry, ↓reduceIte]
      · right
        have randomLen : ((initial ω.1).coins.val.take 32).length = 32 := by
          rw [List.length_take, (initial ω.1).coins.property]
          rfl
        have shareLen := share_size shape.group success
        obtain ⟨tag, ok⟩ := negotiation _ _ randomLen retry shareLen
        have exactSize := respond_length issue f (initial ω.1) shape en parsed success retry tag ok
        exact exactSize.trans (sizes ω.1.1 ((support ω).mp hw).1.1 _ _ rfl chosen
          _ _ randomLen retry shareLen)

end TlsAuthentication.Witness.Site.Direct
