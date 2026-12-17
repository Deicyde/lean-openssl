module

public import TlsAuthentication.Foundations.Channel
public import tls.Messages.HelloChecks
public import tls.Messages.Validation
public import tls.Records.Output
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session

/-!
# A first-flight service with finite, single-use session slots

All constraints below are about one server transition and its own input buffers.
The policy can inspect public configuration and packets. It cannot inspect another
slot, a private signing key or the secret part of a key exchange. The last reply
of a session commits the signature, Finished and protected records atomically.
Implementations that release a signature before finishing need a different model.
-/

namespace TlsAuthentication.Foundations
open Targets Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation

namespace Service

/-- After HRR the first offer and public retry are retained. A consumed identifier
cannot be assigned to another connection in this experiment. -/
public structure Slot where
  pending : Bytes := []
  retry : Option (Handshake × Incoming) := none
  consumed : Bool := false

/-- All choices made before the server computes its share. The offer here is
the one to be answered, including the second offer on the retry path. -/
public structure Draft where
  offer : Handshake
  group : NamedGroup
  name : Bytes
  key : Key
  algorithm : SignatureScheme
  extensions : Incoming
  request : Option Incoming
  certificate : Incoming

public inductive Directive where
  | buffer
  | reject
  | retry (first : Handshake) (hrr : Incoming)
  | issue (draft : Draft)

/-- Parse a single SNI host byte-for-byte. Exclude a second server_name
extension and exclude ambiguous lists containing more than one name. -/
@[expose] public def Names (offer : ClientHello) (name : Bytes) : Prop :=
  ∃ ext names item,
    (offer.extensionList.filter (fun e => e.extension_type == ExtensionType.server_name)) = [ext] ∧
    Codec.decodeExact (α := ServerNameList) ext.extension_data.items = some names ∧
    names.server_name_list.items = [item] ∧ item.name_type = NameType.host_name ∧
    item.name.items = name

/-- Service authorization comes from the directory, independently of the path
validator. The selected published leaf must actually appear first on the wire. -/
@[expose] public def Enrolled (p : PublicInput) (d : Draft) : Prop :=
  ∃ grant ∈ p.directory, grant.key = d.key ∧ grant.name = d.name ∧
    grant.start ≤ p.epoch ∧ p.epoch < grant.stop ∧
    ∃ chain head tail leaf,
      Codec.decodeExact (α := Spec.TlsClient.Certificate) d.certificate.body.items = some chain ∧
      chain.certificate_request_context.items = [] ∧ chain.certificate_list.items = head :: tail ∧
      p.publicCertificates[grant.certificateIndex]? = some head.cert_data.items ∧
      Spec.X509.decode head.cert_data.items = some leaf ∧
      Spec.Keys.publicKey leaf.tbsCertificate.subjectPublicKeyInfo = some d.key

@[expose] public def clear (m : Handshake) : Bytes :=
  plain ContentType.handshake ProtocolVersion.tls1_2 (Wire.bytes m)

/-- Reassemble one clear offer, then emit a single public, validated retry.
Saving this pair and starting an empty input buffer enforces the causal order. -/
@[expose] public def RetryStep (slot : Slot) (first : Handshake) (hrr : Incoming) : Prop :=
  slot.retry = none ∧ ClearRecords slot.pending (Wire.bytes first) ∧
  (Wire.bytes hrr.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength ∧
  hrr.endsRecord = true ∧
  ∃ ch sh, clientHelloMessage (Wire.bytes first) = some ch ∧
    ch.encode = first.body.items ∧ serverHelloOf (Wire.bytes hrr.toHandshake) = some sh ∧
    Codec.encode sh = hrr.body.items ∧
    isHelloRetryRequest sh = true ∧ helloRetryRequestIsValid ch sh = true

/-- Commit to the first offered share of this group and the advertised scheme. -/
@[expose] public def Selected (slot : Slot) (d : Draft) (offer : ClientHello)
    (client : KeyShareEntry) : Prop :=
  ClearRecords slot.pending (Wire.bytes d.offer) ∧
  clientHelloMessage (Wire.bytes d.offer) = some offer ∧ offer.encode = d.offer.body.items ∧
  Names offer d.name ∧
  d.group ∈ supportedGroups ∧ d.group ∈ offeredGroups offer ∧
  (offeredShares offer).find? (fun k => k.group == d.group) = some client ∧
  d.algorithm ∈ offeredSignatureAlgorithms offer ∧ d.algorithm ∈ supportedSignatureAlgorithms ∧
  schemeIsLegalInCertificateVerify d.algorithm = true ∧
  ∀ first hrr, slot.retry = some (first, hrr) →
    ∃ original, clientHelloMessage (Wire.bytes first) = some original ∧
      original.encode = first.body.items ∧ Names original d.name ∧ original.random = offer.random ∧
      original.legacy_session_id = offer.legacy_session_id

/-- Bind the public server share and negotiated suite to the actual ServerHello. -/
@[expose] public def Negotiated (slot : Slot) (offer : ClientHello) (group : NamedGroup)
    (random share : Bytes) (hello : Incoming) (suite : Spec.Tls13.Suite) : Prop :=
  (Wire.bytes hello.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength ∧
  hello.endsRecord = true ∧
  ∃ sh entry, serverHelloOf (Wire.bytes hello.toHandshake) = some sh ∧
    Codec.encode sh = hello.body.items ∧
    sh.legacy_version = ProtocolVersion.tls1_2 ∧ sh.random.toList = random ∧
    sh.random ≠ helloRetryRequestRandom ∧
    serverHelloIsValid offer
      (slot.retry.bind (fun pair => serverHelloOf (Wire.bytes pair.2.toHandshake))) sh = true ∧
    serverShare sh = some entry ∧ entry.group = group ∧ entry.key_exchange.items = share ∧
    Spec.Tls13.cipherSuiteOf? sh.cipher_suite = some suite ∧ Channel.Offered suite

/-- All protected records use the server's handshake traffic key, successive
sequence numbers starting at zero, and no padding. Each message ends a record. -/
@[expose] public def sealRecords (secret : Secret) (seq : Nat) : List Bytes → Option Bytes
  | [] => some []
  | msg :: rest => do
    let k := TrafficKeys.mk secret 0
    if h : 8 ≤ k.iv.length then
      if seq ≥ 2^64 - 1 then return ← none
      let raw ← Spec.Tlsrecord.protect secret.suite k.key k.iv h (UInt64.ofNat seq)
        ContentType.handshake msg 0
      return raw ++ (← sealRecords secret (seq + 1) rest)
    else none

@[expose] public def messages (b : Wire) : List Bytes :=
  [Wire.bytes b.extensions.toHandshake] ++
    b.request.toList.map (fun m => Wire.bytes m.toHandshake) ++
    [Wire.bytes b.certificate.toHandshake, Wire.bytes b.signature.toHandshake,
      Wire.bytes b.finished.toHandshake]

@[expose] public def flight (slot : Slot) (d : Draft) (hello signature finished : Incoming) : Wire :=
  { clientHello := (slot.retry.map Prod.fst).getD d.offer
    retry := slot.retry.map (fun previous => (previous.2, d.offer))
    serverHello := hello
    extensions := d.extensions
    request := d.request
    certificate := d.certificate
    signature
    finished }

/-- The input ends at Certificate. Its construction is independent of whether
the credential is present and whether the signing algorithm succeeds. -/
@[expose] public def signingInput (slot : Slot) (d : Draft) (hello : Incoming)
    (suite : Spec.Tls13.Suite) : Bytes :=
  let start := match slot.retry with
    | none => Wire.bytes d.offer
    | some (first, hrr) =>
      Wire.frame 254 (Spec.Tls13.transcriptHash suite (Wire.bytes first)) ++
      Wire.bytes hrr.toHandshake ++ Wire.bytes d.offer
  let throughLeaf := start ++ Wire.bytes hello.toHandshake ++ Wire.bytes d.extensions.toHandshake ++
    (d.request.toList.flatMap (fun req => Wire.bytes req.toHandshake)) ++
    Wire.bytes d.certificate.toHandshake
  signedContent (Spec.Tls13.transcriptHash suite throughLeaf)

/-- First compute the handshake transcript, then sign. Only the canonical
signature and Finished encodings are allowed. No trailing response bytes or
extra log entries can be used to transfer private data. -/
@[expose] public def Emit {S : Type} (srv : Server S) (s : S) (id : Nat)
    (slot : Slot) (d : Draft) (offer : ClientHello) (hello : Incoming)
    (suite : Spec.Tls13.Suite) (shared coins output reply : Bytes) (entries : History) : Prop :=
  ∃ (cv : CertificateVerify) (signature finished : Incoming) (protectedBytes : Bytes),
    let b := flight slot d hello signature finished
    let before : Session := {
      offer, suite, sharedSecret := shared
      helloTranscript := b.helloBytes suite
      serverMessages := (messages b).dropLast.flatten }
    let signed := signingInput slot d hello suite
    let op : Signing := ⟨id, d.key, d.algorithm, signed, coins, cv.signature.items⟩
    b.Valid ∧ (∀ m ∈ [b.extensions, b.certificate, b.signature] ++ b.request.toList,
      m.endsRecord = true) ∧
    srv.keyExchange (srv.ephemeral s id) b.outboundClear b.inboundClear =
      some (offer, suite, shared) ∧
    b.signedBytes suite = signed ∧ op.output = output ∧ output.length < 2^16 ∧
    cv.algorithm = d.algorithm ∧ Codec.encode cv = signature.body.items ∧
    ParsedSignature signature.toHandshake cv ∧ verifySignature d.key d.algorithm signed op.output = true ∧
    finished.body.items = expectedFinished before ∧
    ((messages b).flatMap fragments).length ≤ Channel.maxSeals ∧
    sealRecords before.serverHandshakeSecret 0 ((messages b).flatMap fragments) = some protectedBytes ∧
    reply = clear hello.toHandshake ++ protectedBytes ∧
    entries = [.sign op, .finish id ⟨d.name, d.key, before, finished.toHandshake⟩]

end Service

/-- The policy constructs only public data. Its final builder gets the selected
ServerHello random and public share, never the shared secret or signing coins. -/
public structure ServicePlan (S : Type) where
  slots : Nat
  signCoins : S → Nat → Bytes
  profile : S → PublicInput
  slot : S → Nat → Service.Slot
  choose : PublicInput → Nat → Service.Slot → Service.Directive
  hello : PublicInput → Service.Slot → Service.Draft → Bytes → Bytes → Incoming

namespace ServicePlan
open Service
variable {S : Type} (plan : ServicePlan S)

/-- The first 32 bytes of each 96-byte tape are the ServerHello random.
The next 32 bytes supply an X25519 scalar, or the remaining 64 bytes supply
the hybrid encapsulation coins and scalar. An absent credential, failure of
key exchange or a failed signing request consumes the slot with no output.
Every successful call to the signing primitive must yield a valid, encodable
signature and the corresponding signed flight in that same transition. -/
@[expose] public def Send (srv : Server S) (s : S) (id : Nat) (slot : Slot) (d : Draft)
    (reply : Bytes) (entries : History) : Prop :=
  let tape := srv.ephemeral s id
  let random := tape.take 32
  tape.length = 96 ∧ Enrolled (plan.profile s) d ∧
  ∃ offer client, Selected slot d offer client ∧
    match Channel.serverExchange d.group client.key_exchange.items
        ((tape.drop 32).take (Channel.serverWidth d.group)) with
    | none => reply = [] ∧ entries = []
    | some (share, shared) =>
      if random = helloRetryRequestRandom.toList then reply = [] ∧ entries = []
      else
        let hello := plan.hello (plan.profile s) slot d random share
        ∃ suite, Negotiated slot offer d.group random share hello suite ∧
          let coins := plan.signCoins s id
          let signed := signingInput slot d hello suite
          match (srv.credential s d.key).bind (fun sk => srv.sign sk d.algorithm signed coins) with
          | none => reply = [] ∧ entries = []
          | some output => Emit srv s id slot d offer hello suite shared coins output reply entries

/-- The only state change visible to a future action is in this session's buffer.
Once a session signs it cannot answer another request under that identifier. -/
@[expose] public def Step (srv : Server S) (s : S) (id : Nat) (packet : Bytes)
    (next : S) (reply : Bytes) (entries : History) : Prop :=
  if id < plan.slots ∧ (plan.slot s id).consumed = false then
    let slot := { plan.slot s id with pending := (plan.slot s id).pending ++ packet }
    plan.profile next = plan.profile s ∧ srv.credential next = srv.credential s ∧
    srv.ephemeral next = srv.ephemeral s ∧ plan.signCoins next = plan.signCoins s ∧
    (∀ j, j ≠ id → plan.slot next j = plan.slot s j) ∧
    match plan.choose (plan.profile s) id slot with
    | .buffer => reply = [] ∧ entries = [] ∧ plan.slot next id = slot
    | .reject => reply = [] ∧ entries = [] ∧ plan.slot next id = { consumed := true }
    | .retry first hrr =>
      RetryStep slot first hrr ∧ reply = clear hrr.toHandshake ∧ entries = [] ∧
      plan.slot next id = { retry := some (first, hrr) }
    | .issue d =>
      plan.slot next id = { consumed := true } ∧ plan.Send srv s id slot d reply entries
  else next = s ∧ reply = [] ∧ entries = []

end ServicePlan

/-- Local operational premises only. They quantify over arbitrary server calls,
without reference to a client run, an acceptance event, or a matching peer. -/
public structure HonestServer {Ω S A : Type} (g : Game Ω S A) (plan : ServicePlan S) : Prop where
  initial : ∀ ω, g.law.support ω →
    plan.profile (g.initial ω) = g.publicInput ω ∧ ∀ id, plan.slot (g.initial ω) id = {}
  credential : ∀ s key sk, g.server.credential s key = some sk → g.server.publicKey sk = some key
  transition : ∀ s id packet next reply entries,
    g.server.receive s id packet = (next, reply, entries) →
    plan.Step g.server s id packet next reply entries

end TlsAuthentication.Foundations
