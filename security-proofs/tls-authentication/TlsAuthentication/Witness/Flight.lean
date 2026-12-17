module

public import TlsAuthentication.Witness.Responder
import all TlsAuthentication.Signature
import all tls.Messages.Extensions
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Wire.PresentationTheorems
import all tls.Wire.Presentation
import all tls.Wire
import all tls.ClientComp
import all tls.KeySchedule
import all Block
import all Endian
import all EndianTheorems

/-!
# A direct Ed25519/X25519 server flight

The public front end selects a request and formats the ServerHello. The
responder itself parses the offer, computes the X25519 result, checks the
retry sentinel, signs the transcript, constructs Finished, seals records
and records its two private events. The theorem concerns server behavior.
It does not assert that the client completes a connection.
-/

namespace TlsAuthentication.Witness.Site.Direct
open Targets Foundations Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

public abbrev suite := Spec.Tls13.aes128GcmSha256

private theorem cvsize (cv : CertificateVerify) :
    (Codec.encode cv).length = 4 + cv.signature.items.length := by
  change (Codec.encode cv.algorithm ++ cv.signature.encode).length = _
  have len : (Codec.encode cv.algorithm).length = 2 :=
    Spec.Endian.length_beFixedBytes _ _
  have w : lengthFieldWidth (2^16-1) = 2 := by decide +kernel
  have flat : cv.signature.items.flatMap Codec.encode = cv.signature.items :=
    List.flatMap_singleton' _
  unfold Vec.encode Vec.contents
  rw [List.length_append, len, List.length_append, Spec.Endian.length_beFixedBytes, w, flat]
  omega

@[expose] public def cvMessage (cv : CertificateVerify) : Incoming :=
  ⟨⟨HandshakeType.certificate_verify, opaqueOf (Codec.encode cv) ⟨Nat.zero_le _, by
    have le := cv.signature.le_ceiling
    have flat : cv.signature.items.flatMap Codec.encode = cv.signature.items :=
      List.flatMap_singleton' _
    rw [flat] at le
    rw [cvsize]
    omega⟩⟩, true⟩

public theorem cv_parsed (cv : CertificateVerify) :
    ParsedSignature (cvMessage cv).toHandshake cv := by
  refine ⟨Codec.encode cv.signature, ?_, ?_⟩
  · change decodeField SignatureScheme (Codec.encode cv.algorithm ++ Codec.encode cv.signature) = _
    rw [decodeField, (LawfulCodec.decode_eq_some_iff _ cv.algorithm (Codec.encode cv.signature)).mpr rfl]
    rfl
  · rw [decodeWhole, (LawfulCodec.decodeExact_eq_some_iff _ cv.signature).mpr rfl]
    rfl

private theorem finished_length (s : Session) :
    (expectedFinished s).length = s.suite.hash.L := by
  rw [expectedFinished, Vector.length_toList]
  rfl

@[expose] public def finishMessage (s : Session) : Incoming :=
  ⟨⟨HandshakeType.finished, opaqueOf (expectedFinished s) ⟨Nat.zero_le _, by
    rw [finished_length]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le s.suite.hashLen_lt (by decide))⟩⟩, true⟩

private theorem one_fragment (h : Handshake)
    (le : (Wire.bytes h).length ≤ Spec.Tlsrecord.maxPlaintextLength) :
    fragments (Wire.bytes h) = [Wire.bytes h] := by
  have pos : 0 < (Wire.bytes h).length := by simp [Wire.bytes, Wire.frame]
  have eq : ((Wire.bytes h).length + Spec.Tlsrecord.maxPlaintextLength - 1) /
      Spec.Tlsrecord.maxPlaintextLength = 1 := by
    unfold Spec.Tlsrecord.maxPlaintextLength at *
    omega
  unfold fragments
  dsimp only
  rw [eq, show List.range 1 = [0] by rfl]
  simp only [List.map_cons, List.map_nil, Nat.zero_mul, List.drop_zero, List.take_of_length_le le]

open Spec.Tlsrecord in
private theorem nonce_size (iv : Bytes) (seq : UInt64) (h : 8 ≤ iv.length)
    (len : iv.length = 12) : (perRecordNonce iv seq h).length = 12 := by
  unfold perRecordNonce Spec.Block.xorBytes
  rw [List.length_zipWith, List.length_append, List.length_replicate,
    Spec.Endian.length_beFixedBytes, len]
  rfl

private theorem decodable {n : Nat} {bs : Bytes} (h : bs.length = n+1) :
    ∃ v : Vector UInt8 (n+1), Codec.decodeExact bs = some v := by
  let v : Vector UInt8 (n+1) := ⟨bs.toArray, by simpa using h⟩
  refine ⟨v, (LawfulCodec.decodeExact_eq_some_iff _ v).mpr ?_⟩
  change v.toList = bs
  simp [v]

open Spec.Tlsrecord in
private theorem protect_exists (k iv msg : Bytes) (h : 8 ≤ iv.length)
    (keyLen : k.length = 16) (ivLen : iv.length = 12)
    (nonempty : msg ≠ []) (cap : msg.length ≤ maxPlaintextLength)
    (seq : Nat) (seqCap : seq < 2^64 - 1) :
    ∃ packet, protect suite k iv h (UInt64.ofNat seq) ContentType.handshake msg 0 =
      some packet := by
  have seqOk : UInt64.ofNat seq ≠ lastSequenceNumber := by
    intro eq
    have eq' := congrArg UInt64.toNat eq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at eq'
    change seq = 2^64 - 1 at eq'
    omega
  have allowed : ContentType.handshake ∈ protectedContentTypes := by decide
  have le : ¬maxCiphertextLength < (innerPlaintext msg ContentType.handshake 0).length +
      tagLength suite.aead := by
    have tag : tagLength suite.aead = 16 := rfl
    unfold maxPlaintextLength at cap
    rw [tag, innerPlaintext, List.length_append, List.length_append, List.length_replicate]
    change ¬2^14+256 < msg.length + 1 + 0 + 16
    omega
  obtain ⟨n, hn⟩ := decodable (n := 11) (nonce_size iv (UInt64.ofNat seq) h ivLen)
  obtain ⟨a, ha⟩ := decodable (n := 15) keyLen
  unfold protect
  simp only [allowed, nonempty, false_and, not_true_eq_false, Nat.not_lt.mpr cap,
    Nat.add_zero, Nat.not_lt.mpr (Nat.add_le_add_right cap 1), seqOk, ↓reduceIte]
  unfold sealRecord
  dsimp only
  rw [ite_eq_right le]
  simp only [aeadEncrypt, hn, ha, Option.map_some]
  exact ⟨_, rfl⟩


/-- Every list of complete, short handshake messages in the seal budget
produces a ciphertext. This is totality, independent of AEAD security. -/
public theorem seal_exists (secret : Secret) (alg : secret.suite = suite)
    (xs : List Handshake)
    (short : ∀ m ∈ xs, (Wire.bytes m).length ≤ Spec.Tlsrecord.maxPlaintextLength)
    (seq : Nat) (cap : seq + xs.length ≤ Channel.maxSeals) :
    ∃ packet, Service.sealRecords secret seq ((xs.map Wire.bytes).flatMap fragments) =
      some packet := by
  induction xs generalizing seq with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    have hx := short x (List.mem_cons_self ..)
    rw [List.length_cons] at cap
    have hs : seq < 2^64 - 1 := by unfold Channel.maxSeals at cap; omega
    obtain ⟨rest, hr⟩ := ih (fun m hm => short m (List.mem_cons_of_mem _ hm)) (seq + 1) (by omega)
    let keys := TrafficKeys.mk secret 0
    have kl : keys.key.length = 16 := by
      change (Spec.Tls13.writeKey secret.suite secret.secret).toList.length = _
      rw [Vector.length_toList, alg]
    have il : keys.iv.length = 12 := by
      change (Spec.Tls13.writeIv secret.suite secret.secret).toList.length = _
      rw [Vector.length_toList, alg]
      rfl
    have iv : 8 ≤ keys.iv.length := by omega
    have nonempty : Wire.bytes x ≠ [] := by simp [Wire.bytes, Wire.frame]
    obtain ⟨packet, hp⟩ := protect_exists _ _ _ iv kl il nonempty hx _ hs
    rw [← alg] at hp
    refine ⟨packet ++ rest, ?_⟩
    rw [List.map_cons, List.flatMap_cons, one_fragment _ hx, List.singleton_append,
      Service.sealRecords]
    rw [dite_eq_left iv, ite_eq_right (Nat.not_le.mpr hs), hp]
    simp only [Option.bind_eq_bind, Option.bind_some, hr]
    rfl

/-- The service supports one direct AES-128-GCM flight and no retry.
Only public message selection and ServerHello serialization are parameters. -/
public structure Front where
  select : PublicInput → Service.Slot → Option Service.Draft
  hello : Service.Slot → Service.Draft → Bytes → Bytes → Incoming

/-- Header and size checks that can be made when formatting a draft. -/
public structure Shape (slot : Service.Slot) (d : Service.Draft) : Prop where
  direct : slot.retry = none
  group : d.group = NamedGroup.x25519
  algorithm : d.algorithm = SignatureScheme.ed25519
  start : d.offer.msg_type = HandshakeType.client_hello
  extensions : d.extensions.msg_type = HandshakeType.encrypted_extensions
  certificate : d.certificate.msg_type = HandshakeType.certificate
  noRequest : d.request = none
  endExt : d.extensions.endsRecord = true
  endCert : d.certificate.endsRecord = true
  sizeExt : (Wire.bytes d.extensions.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength
  sizeCert : (Wire.bytes d.certificate.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength

/-- Local public checks only. In particular no signing, record encryption,
private history, client acceptance or probability assertion appears here. -/
@[expose] public def Ready (issue : Issuer) (f : Front) : Prop :=
  ∀ seed slot d, slot.consumed = false → f.select (profile issue seed) slot = some d →
    Shape slot d ∧ Service.Enrolled (profile issue seed) d ∧
    ∃ offer client, Service.Selected slot d offer client ∧
      ∀ random share : Bytes, random.length = 32 → random ≠ helloRetryRequestRandom.toList →
        share.length = 32 →
        let hello := f.hello slot d random share
        hello.msg_type = HandshakeType.server_hello ∧
          Service.Negotiated slot offer d.group random share hello suite

/-- Recover the same exchange from the exact two wire messages. Require
the server's public randomness, suite, selected group and share to agree. -/
@[expose] public def exchange (tape fromClient fromServer : Bytes) :
    Option (ClientHello × Spec.Tls13.Suite × Bytes) := do
  let offer ← clientHelloMessage fromClient
  let sh ← serverHelloOf fromServer
  let client ← (offeredShares offer).find? (fun k => k.group == NamedGroup.x25519)
  let peer ← serverShare sh
  let (share, shared) ← Channel.serverExchange NamedGroup.x25519 client.key_exchange.items
    ((tape.drop 32).take 32)
  if sh.random.toList = tape.take 32 ∧ peer.group = NamedGroup.x25519 ∧
      peer.key_exchange.items = share then
    let chosen ← Spec.Tls13.cipherSuiteOf? sh.cipher_suite
    return (offer, chosen, shared)
  else none

/-- Handshake state immediately before Finished. -/
@[expose] public def session (offer : ClientHello) (shared : Bytes) (b : Wire) : Session :=
  { offer, suite, sharedSecret := shared, helloTranscript := b.helloBytes suite,
    serverMessages := (Service.messages b).dropLast.flatten }

@[expose] public def protectedReply (slot : Service.Slot) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes) (cv : CertificateVerify) :
    Bytes × History :=
  let signature := cvMessage cv
  let before := session offer shared (Service.flight slot d hello signature signature)
  let finished := finishMessage before
  let b := Service.flight slot d hello signature finished
  let op : Signing := ⟨0, d.key, d.algorithm, Service.signingInput slot d hello suite, [],
    cv.signature.items⟩
  match Service.sealRecords before.serverHandshakeSecret 0
      ((Service.messages b).flatMap fragments) with
  | none => ([], [])
  | some ciphertext => (Service.clear hello.toHandshake ++ ciphertext,
      [.sign op, .finish 0 ⟨d.name, d.key, before, finished.toHandshake⟩])

@[expose] public def complete (sk : Bytes) (slot : Service.Slot) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes) : Bytes × History :=
  let signed := Service.signingInput slot d hello suite
  match (credential sk d.key).bind (fun k => sign k d.algorithm signed []) with
  | none => ([], [])
  | some output =>
    if h : output.length = 64 then
      protectedReply slot d offer hello shared
        ⟨d.algorithm, opaqueOf output ⟨Nat.zero_le _, by omega⟩⟩
    else ([], [])

@[expose] public def respond (f : Front) (sk tape : Bytes) (slot : Service.Slot)
    (d : Service.Draft) : Bytes × History :=
  match clientHelloMessage (Wire.bytes d.offer) with
  | none => ([], [])
  | some offer =>
    match (offeredShares offer).find? (fun k => k.group == d.group) with
    | none => ([], [])
    | some client =>
      match Channel.serverExchange d.group client.key_exchange.items
          ((tape.drop 32).take (Channel.serverWidth d.group)) with
      | none => ([], [])
      | some (share, shared) =>
        if tape.take 32 = helloRetryRequestRandom.toList then ([], [])
        else complete sk slot d offer (f.hello slot d (tape.take 32) share) shared

@[expose] public def responder (f : Front) : Responder :=
  ⟨f.select, fun _ => f.hello, respond f, exchange⟩


variable {slot : Service.Slot} {d : Service.Draft} {offer : ClientHello}
  {client : KeyShareEntry} {tape share shared : Bytes} {hello : Incoming}

private theorem share_size (g : d.group = NamedGroup.x25519)
    (success : Channel.serverExchange d.group client.key_exchange.items
      ((tape.drop 32).take (Channel.serverWidth d.group)) = some (share, shared)) :
    share.length = 32 := by
  rw [g, Channel.serverExchange, ite_eq_left rfl] at success
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at success
  obtain ⟨k, _, x, _, out⟩ := success
  split at out
  · contradiction
  · cases out; exact Vector.length_toList

private theorem exchange_ok (shape : Shape slot d)
    (parsed : Service.Selected slot d offer client)
    (success : Channel.serverExchange d.group client.key_exchange.items
      ((tape.drop 32).take (Channel.serverWidth d.group)) = some (share, shared))
    (ok : Service.Negotiated slot offer d.group (tape.take 32) share hello suite) :
    exchange tape (Wire.bytes d.offer) (Wire.bytes hello.toHandshake) =
      some (offer, suite, shared) := by
  obtain ⟨_, read, _, _, _, _, found, _⟩ := parsed
  obtain ⟨_, _, sh, entry, dec, _, _, random, _, _, peer, group, bytes, alg, _⟩ := ok
  rw [shape.group] at found group success
  change Channel.serverExchange NamedGroup.x25519 client.key_exchange.items
    ((tape.drop 32).take 32) = _ at success
  unfold exchange
  simp only [read, dec, found, peer, success, Option.bind_eq_bind, Option.bind_some,
    random, group, bytes, and_self, ↓reduceIte, alg]
  rfl

private theorem sess_eq (offer : ClientHello) (shared : Bytes)
    (slot : Service.Slot) (d : Service.Draft) (hello sig fin : Incoming) :
    session offer shared (Service.flight slot d hello sig fin) =
    session offer shared (Service.flight slot d hello sig sig) := by
  unfold session Service.messages Service.flight
  cases d.request <;> rfl

private theorem signed_eq (slot : Service.Slot) (d : Service.Draft)
    (hello sig fin : Incoming) :
    (Service.flight slot d hello sig fin).signedBytes suite =
      Service.signingInput slot d hello suite := by
  unfold Service.flight Service.signingInput Wire.signedBytes Wire.throughCertificate
    Wire.beforeCertificate Wire.helloBytes
  cases slot.retry <;> rfl

private theorem wire_ok (shape : Shape slot d) (tag : hello.msg_type = HandshakeType.server_hello)
    (cv : CertificateVerify) (s : Session) :
    let b := Service.flight slot d hello (cvMessage cv) (finishMessage s)
    b.Valid ∧ (∀ m ∈ [b.extensions, b.certificate, b.signature] ++ b.request.toList,
      m.endsRecord = true) := by
  simp only [Service.flight, Wire.Valid, shape.direct, shape.noRequest, Option.map_none,
    Option.getD_none, Option.toList_none, List.append_nil]
  refine ⟨⟨shape.start, by simp, tag, shape.extensions, by simp, shape.certificate,
    rfl, rfl, rfl⟩, ?_⟩
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact shape.endExt
  · exact shape.endCert
  · rfl

private theorem bytes_length (m : Handshake) : (Wire.bytes m).length = 4 + m.body.items.length := by
  rw [Wire.bytes, Wire.frame, List.length_append]
  rfl

private theorem records (shape : Shape slot d) (hello : Incoming) (cv : CertificateVerify)
    (len : cv.signature.items.length = 64) (s : Session) (alg : s.suite = suite) :
    let b := Service.flight slot d hello (cvMessage cv) (finishMessage s)
    let parts := (Service.messages b).flatMap fragments
    parts.length ≤ Channel.maxSeals ∧
    ∃ ciphertext, Service.sealRecords s.serverHandshakeSecret 0 parts = some ciphertext := by
  let sig := (cvMessage cv).toHandshake
  let fin := (finishMessage s).toHandshake
  have hsig : (Wire.bytes sig).length ≤ Spec.Tlsrecord.maxPlaintextLength := by
    rw [bytes_length]
    change 4 + (Codec.encode cv).length ≤ _
    rw [cvsize, len]
    decide
  have hfin : (Wire.bytes fin).length ≤ Spec.Tlsrecord.maxPlaintextLength := by
    rw [bytes_length]
    change 4 + (expectedFinished s).length ≤ _
    rw [finished_length, alg]
    decide
  let xs := [d.extensions.toHandshake, d.certificate.toHandshake, sig, fin]
  have short : ∀ m ∈ xs, (Wire.bytes m).length ≤ Spec.Tlsrecord.maxPlaintextLength := by
    intro m hm
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact shape.sizeExt
    · exact shape.sizeCert
    · exact hsig
    · exact hfin
  have msgs : Service.messages (Service.flight slot d hello (cvMessage cv) (finishMessage s)) =
      xs.map Wire.bytes := by
    unfold Service.messages Service.flight
    rw [shape.noRequest]
    rfl
  dsimp only
  rw [msgs]
  refine ⟨?_, seal_exists _ alg xs short 0 (by change 0 + 4 ≤ Channel.maxSeals; decide)⟩
  simp only [xs, List.map_cons, List.map_nil, List.flatMap_cons, one_fragment _ shape.sizeExt,
    one_fragment _ shape.sizeCert, one_fragment _ hsig, one_fragment _ hfin,
    List.flatMap_nil, List.singleton_append, List.length_cons, List.length_nil]
  decide


variable {issue : Issuer} {f : Front} {s : State}

attribute [local irreducible] credential sign publicKey key secret Service.sealRecords
  Service.signingInput Spec.TlsClient.verifySignature Channel.serverExchange

set_option maxRecDepth 8192 in
private theorem emits (shape : Shape slot d) (tag : hello.msg_type = HandshakeType.server_hello)
    (matched : exchange s.coins.val (Wire.bytes d.offer) (Wire.bytes hello.toHandshake) =
      some (offer, suite, shared)) (cv : CertificateVerify)
    (alg : cv.algorithm = d.algorithm) (len : cv.signature.items.length = 64)
    (verified : verifySignature d.key d.algorithm (Service.signingInput slot d hello suite)
      cv.signature.items = true) :
    let out := protectedReply slot d offer hello shared cv
    Service.Emit (server issue (responder f)) s 0 slot d offer hello suite shared []
      cv.signature.items out.1 out.2 ∧ out.2 ≠ [] := by
  let sig := cvMessage cv
  let before := session offer shared (Service.flight slot d hello sig sig)
  let fin := finishMessage before
  let b := Service.flight slot d hello sig fin
  have hb := wire_ok shape tag cv before
  obtain ⟨cap, ciphertext, sealed⟩ := records shape hello cv len before rfl
  have hx : (server issue (responder f)).keyExchange
      ((server issue (responder f)).ephemeral s 0) b.outboundClear b.inboundClear =
      some (offer, suite, shared) := by
    simp only [b, Wire.outboundClear, Wire.inboundClear, Service.flight, shape.direct,
      Option.map_none, Option.getD_none, Option.toList_none, List.flatMap_nil,
      List.append_nil, List.nil_append]
    exact matched
  have eq := sess_eq offer shared slot d hello sig fin
  unfold session at eq
  dsimp only [before, sig] at sealed
  simp only [protectedReply, sealed]
  constructor
  · refine ⟨cv, sig, fin, ciphertext, ?_⟩
    dsimp only
    rw [eq]
    exact ⟨hb.1, hb.2, hx, signed_eq .., rfl, by rw [len]; decide, alg, rfl, cv_parsed cv,
      verified, rfl, cap, sealed, rfl, rfl⟩
  · exact List.cons_ne_nil _ _

private theorem key_of_enrolled {seed : Bytes} (en : Service.Enrolled (profile issue seed) d) :
    key seed = d.key := by
  obtain ⟨g, member, hk, _⟩ := en
  change g ∈ [grant seed] at member
  cases List.mem_singleton.mp member
  exact hk

/-- The actual credential exists for every enrolled selection. The server
does sign in the success branch, and the private history is nonempty. -/
public theorem completes (issue : Issuer) (f : Front) (s : State)
    (shape : Shape slot d) (en : Service.Enrolled (profile issue s.seed) d)
    (tag : hello.msg_type = HandshakeType.server_hello)
    (matched : exchange s.coins.val (Wire.bytes d.offer) (Wire.bytes hello.toHandshake) =
      some (offer, suite, shared)) :
    let out := complete (secret s.seed) slot d offer hello shared
    ∃ output, ((server issue (responder f)).credential s d.key).bind
        (fun k => (server issue (responder f)).sign k d.algorithm
          (Service.signingInput slot d hello suite) []) = some output ∧
      Service.Emit (server issue (responder f)) s 0 slot d offer hello suite shared []
        output out.1 out.2 ∧ out.2 ≠ [] := by
  have hk : publicKey (secret s.seed) = some d.key := by
    rw [derives, key_of_enrolled en]
  have hd := credential_found hk
  obtain ⟨_, output, _, _, hs⟩ := sign_exists (sk := secret s.seed)
    (by unfold secret; simp) (Service.signingInput slot d hello suite)
  rw [← shape.algorithm] at hs
  obtain ⟨len, verified⟩ := sign_valid hk hs
  let cv : CertificateVerify := ⟨d.algorithm, opaqueOf output ⟨Nat.zero_le _, by omega⟩⟩
  have signed : (credential (secret s.seed) d.key).bind (fun k =>
      sign k d.algorithm (Service.signingInput slot d hello suite) []) = some output := by
    rw [hd, Option.bind_some, hs]
  refine ⟨output, ?_, ?_⟩
  · simp only [server]
    exact signed
  simp only [complete, signed, dite_eq_left len]
  exact emits (f := f) (issue := issue) shape tag matched cv rfl len verified


/-- If public selection succeeds and X25519 succeeds with a non-retry
random, the actual responder emits a signed flight. No assumption on which
client runs reach this branch is needed. -/
public theorem responds (issue : Issuer) (f : Front) (s : State)
    (shape : Shape slot d) (en : Service.Enrolled (profile issue s.seed) d)
    (parsed : Service.Selected slot d offer client)
    (success : Channel.serverExchange d.group client.key_exchange.items
      ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) = some (share, shared))
    (fresh : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList)
    (tag : (f.hello slot d (s.coins.val.take 32) share).msg_type = HandshakeType.server_hello)
    (ok : Service.Negotiated slot offer d.group (s.coins.val.take 32) share
      (f.hello slot d (s.coins.val.take 32) share) suite) :
    let out := (responder f).respond (secret s.seed) s.coins.val slot d
    ∃ output, ((server issue (responder f)).credential s d.key).bind
        (fun k => (server issue (responder f)).sign k d.algorithm
          (Service.signingInput slot d (f.hello slot d (s.coins.val.take 32) share) suite) []) =
            some output ∧
      Service.Emit (server issue (responder f)) s 0 slot d offer
        (f.hello slot d (s.coins.val.take 32) share) suite shared []
        output out.1 out.2 ∧ out.2 ≠ [] := by
  have hx := exchange_ok shape parsed success ok
  have result := completes issue f s shape en tag hx
  obtain ⟨_, read, _, _, _, _, found, _⟩ := parsed
  have eq : (responder f).respond (secret s.seed) s.coins.val slot d =
      complete (secret s.seed) slot d offer (f.hello slot d (s.coins.val.take 32) share) shared := by
    simp only [responder, respond, read, found, success, fresh, ↓reduceIte]
  rw [eq]
  exact result

/-- The public obligations imply the complete local server contract,
including both the failure and success branches of the pinned exchange. -/
public theorem selected (issue : Issuer) (f : Front) (h : Ready issue f) :
    SelectedFlight issue (responder f) := by
  intro s slot d _ openSlot chosen
  obtain ⟨shape, en, offer, client, parsed, negotiation⟩ := h s.seed slot d openSlot chosen
  have read := parsed.2.1
  have found := parsed.2.2.2.2.2.2.1
  refine ⟨s.coins.property, en, offer, client, ?_, ?_⟩
  · exact parsed
  · cases success : Channel.serverExchange d.group client.key_exchange.items
        ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) with
    | none =>
      simp only [server, responder, respond, read, found, success, and_self]
    | some pair =>
      obtain ⟨share, shared⟩ := pair
      by_cases sentinel : s.coins.val.take 32 = helloRetryRequestRandom.toList
      · simp only [server, responder, respond, read, found, success, sentinel, ↓reduceIte, and_self]
      · have randomLen : (s.coins.val.take 32).length = 32 := by
          rw [List.length_take, s.coins.property]
          rfl
        obtain ⟨tag, ok⟩ := negotiation _ _ randomLen sentinel (share_size shape.group success)
        obtain ⟨output, signed, emit, _⟩ := responds issue f s shape en parsed success sentinel tag ok
        simp only [server, plan, responder, success, sentinel, ↓reduceIte]
        refine ⟨suite, ok, ?_⟩
        simp only [server, responder] at signed
        rw [signed]
        exact emit

end TlsAuthentication.Witness.Site.Direct
