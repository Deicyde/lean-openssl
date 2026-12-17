module

public import TlsAuthentication.Witness.Flight
import all TlsAuthentication.Signature
import all TlsAuthentication.Foundations.Signatures
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Messages.HelloChecks
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.KeySchedule
import all tls.Client
import all Endian
import all EndianTheorems

/-!
# Acceptance of the last two direct-flight messages

The certificate path is checked earlier. These lemmas start with its key
and the client's transcript through the certificate, then verify the actual
encoded CertificateVerify and Finished and construct the outgoing Finished.
-/

namespace TlsAuthentication.Witness.Site.Direct
open Targets Foundations Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

public theorem accepts_signature (s : Session) (cv : CertificateVerify) {sk : Bytes} {k : Key}
    (hk : publicKey sk = some k)
    (hs : sign sk cv.algorithm (signedContent (Spec.Tls13.transcriptHash s.suite s.transcript))
      [] = some cv.signature.items)
    (offered : (offeredSignatureAlgorithms s.offer).contains cv.algorithm = true)
    (xs : Trace) :
    Runs (verifyServerSignature s k (cvMessage cv).toHandshake) xs
      (s.record (cvMessage cv).toHandshake) xs := by
  have fits : (schemeIsLegalInCertificateVerify cv.algorithm && schemeFitsKey k cv.algorithm) = true := by
    obtain ⟨len,alg,_,_⟩ := sign_spec hs
    rw [publicKey, dite_eq_left len] at hk
    cases Option.some.inj hk
    rw [alg]
    rfl
  obtain ⟨rest,dec,raw⟩ := cv_parsed cv
  unfold verifyServerSignature
  refine Runs.bind_iff.mpr ⟨(cv.algorithm,rest),xs,Runs.lift_iff.mpr ⟨dec,rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨(),xs,Runs.lift_iff.mpr ⟨?_,rfl⟩,?_⟩
  · simp only [fits,check,ite_true]
  refine Runs.bind_iff.mpr ⟨(),xs,Runs.lift_iff.mpr ⟨?_,rfl⟩,?_⟩
  · simp only [offered,check,ite_true]
  refine Runs.bind_iff.mpr ⟨cv.signature,xs,Runs.lift_iff.mpr ⟨raw,rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨true,xs,?_,?_⟩
  · unfold certificateVerifyIsValidWith
    simp only [offered, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact sign_valid_draws hk hs xs
  exact .done

public theorem accepts_finished (s : Session) :
    verifyServerFinished s (finishMessage s).toHandshake =
      .ok (s.record (finishMessage s).toHandshake) :=
  finished_iff.mpr ⟨rfl,rfl⟩

public theorem client_finished_exists (s : Session) :
    ∃ msg, clientFinished s [] = some msg := by
  let bs := (Spec.Tls13.verifyData s.suite s.clientHandshakeSecret.secret
    (s.transcript ++ ([] : List Bytes).flatten)).toList
  have flat : bs.flatMap Codec.encode = bs := List.flatMap_singleton' bs
  have le : bs.length ≤ 2^24-1 := by
    unfold bs
    rw [Vector.length_toList]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le s.suite.hashLen_lt (by decide))
  have ok : 0 ≤ (bs.flatMap Codec.encode).length ∧ (bs.flatMap Codec.encode).length ≤ 2^24-1 :=
    ⟨Nat.zero_le _, by rw [flat]; exact le⟩
  change ∃ msg, handshake? HandshakeType.finished bs = some msg
  rw [handshake?, vectorOf?, dite_eq_left ok]
  exact ⟨_,rfl⟩

/-- The client's TLS codec and the server's independent length framing
agree on all handshake messages, including the three header length octets. -/
public theorem encoded (m : Handshake) : Codec.encode m = Wire.bytes m := by
  have flat : m.body.items.flatMap Codec.encode = m.body.items := List.flatMap_singleton' _
  have size : m.body.items.length < UInt8.size ^ 3 := by
    have h := m.body.le_ceiling
    rw [flat] at h
    unfold UInt8.size
    omega
  change [m.msg_type] ++ m.body.encode = _
  simp only [Vec.encode, Vec.contents, flat]
  have w : lengthFieldWidth (2^24-1) = 3 := by decide +kernel
  have eq (v : Fin (UInt8.size ^ lengthFieldWidth (2^24-1)))
      (h : v.val = m.body.items.length % UInt8.size ^ lengthFieldWidth (2^24-1)) :
      Spec.Endian.beFixedBytes _ v =
        Spec.Endian.beFixedBytes 3 ⟨m.body.items.length, size⟩ :=
    Spec.Endian.beFixedBytes_congr w _ _ (by rw [h,w,Nat.mod_eq_of_lt size])
  rw [eq _ rfl]
  have mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := UInt8.ofNat_mod_size
  simp only [Spec.Endian.beFixedBytes, Spec.Endian.leFixedBytes, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, UInt8.size, mod, Nat.div_div_eq_div_mul]
  rfl

/-- Client state immediately after the direct encrypted extensions and
certificate, with each message recorded by the pinned session operation. -/
@[expose] public def afterCertificate (d : Service.Draft) (offer : ClientHello)
    (hello : Incoming) (shared : Bytes) : Session :=
  let s : Session := { offer, suite, sharedSecret := shared, helloTranscript := Codec.encode d.offer ++ Codec.encode hello.toHandshake }
  (s.record d.extensions).record d.certificate

public theorem signing_transcript (slot : Service.Slot) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes)
    (direct : slot.retry = none) (noreq : d.request = none) :
    let s := afterCertificate d offer hello shared
    Service.signingInput slot d hello suite =
      signedContent (Spec.Tls13.transcriptHash s.suite s.transcript) := by
  simp only [Service.signingInput, direct, noreq, Option.toList_none, List.flatMap_nil,
    afterCertificate, Session.record, Session.transcript, encoded, List.nil_append,
    List.append_nil, List.append_assoc]

public theorem transcript_before_finished (slot : Service.Slot) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes) (cv : CertificateVerify)
    (direct : slot.retry = none) (noreq : d.request = none) :
    let msg := cvMessage cv
    (afterCertificate d offer hello shared).record msg =
      session offer shared (Service.flight slot d hello msg msg) := by
  simp only [afterCertificate, Session.record, encoded, session, Service.flight, Service.messages,
    Wire.helloBytes, direct, noreq, Option.map_none, Option.getD_none, Option.toList_none,
    List.map_nil, List.nil_append, List.cons_append, List.append_assoc]
  simp [List.dropLast]

/-- The remaining continuation of the pinned handshake after the path check.
The full handshake theorem below checks this factorization definitionally. -/
@[expose] public def suffixProgram (s : Session) (key : Key) : ClientComp Unit := do
  let s ← verifyServerSignature s key (← ClientComp.receive [HandshakeType.certificate_verify])
  let finished ← ClientComp.receive [HandshakeType.finished]
  finished.requireEndOfRecord
  let s ← verifyServerFinished s finished
  let certificate ← match s.certificateRequest with
    | none => pure []
    | some context => do pure [← orInternal (emptyCertificate context)]
  let finished ← orInternal (clientFinished s certificate)
  ClientComp.perform .sendChangeCipherSpec
  ClientComp.perform (.setWriteKeys s.clientHandshakeSecret)
  ClientComp.perform (.send (certificate ++ [finished]))
  ClientComp.perform (.setReadKeys s.serverApplicationSecret)
  ClientComp.perform (.setWriteKeys s.clientApplicationSecret)

/-- Two incoming messages, client final flight and both application keys.
The server computes Finished from its own wire transcript. -/
@[expose] public def suffixTrace (cv : CertificateVerify) (signedSession : Session) : Trace :=
  let finish := finishMessage signedSession
  let complete := signedSession.record finish
  let bytes := (clientFinished complete []).getD []
  [.incoming (cvMessage cv), .incoming finish, .action .sendChangeCipherSpec (),
    .action (.setWriteKeys complete.clientHandshakeSecret) (), .action (.send [bytes]) (),
    .action (.setReadKeys complete.serverApplicationSecret) (),
    .action (.setWriteKeys complete.clientApplicationSecret) ()]

private theorem checked_suffix (s : Session) (cv : CertificateVerify) {sk : Bytes} {k : Key}
    (hk : publicKey sk = some k)
    (hs : sign sk cv.algorithm (signedContent (Spec.Tls13.transcriptHash s.suite s.transcript))
      [] = some cv.signature.items)
    (offered : (offeredSignatureAlgorithms s.offer).contains cv.algorithm = true)
    (noRequest : s.certificateRequest = none) :
    Runs (suffixProgram s k) (suffixTrace cv (s.record (cvMessage cv))) () [] := by
  let signedSession := s.record (cvMessage cv)
  let finish := finishMessage signedSession
  let complete := signedSession.record finish
  obtain ⟨bytes,encodedFin⟩ := client_finished_exists complete
  have no : complete.certificateRequest = none := noRequest
  have trace : suffixTrace cv signedSession =
      [.incoming (cvMessage cv), .incoming finish, .action .sendChangeCipherSpec (),
       .action (.setWriteKeys complete.clientHandshakeSecret) (), .action (.send [bytes]) (),
       .action (.setReadKeys complete.serverApplicationSecret) (),
       .action (.setWriteKeys complete.clientApplicationSecret) ()] := by
    have eq : (clientFinished complete []).getD [] = bytes := by rw [encodedFin]; rfl
    rw [← eq]
    rfl
  rw [trace]
  unfold suffixProgram
  refine Runs.bind_iff.mpr ⟨cvMessage cv, _, Runs.receive_iff.mpr ⟨List.mem_singleton_self _,rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨_, _, accepts_signature s cv hk hs offered _, ?_⟩
  refine Runs.bind_iff.mpr ⟨finish, _, Runs.receive_iff.mpr ⟨List.mem_singleton_self _,rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨(), _, .done, ?_⟩
  refine Runs.bind_iff.mpr ⟨complete, _, Runs.lift_iff.mpr ⟨accepts_finished signedSession,rfl⟩,?_⟩
  simp only [no]
  refine Runs.bind_iff.mpr ⟨[], _, .done, ?_⟩
  simp only [encodedFin, orInternal, List.nil_append]
  refine Runs.bind_iff.mpr ⟨bytes, _, .done, ?_⟩
  refine Runs.bind_iff.mpr ⟨(), _, Runs.perform_iff.mpr rfl, ?_⟩
  refine Runs.bind_iff.mpr ⟨(), _, Runs.perform_iff.mpr rfl, ?_⟩
  refine Runs.bind_iff.mpr ⟨(), _, Runs.perform_iff.mpr rfl, ?_⟩
  refine Runs.bind_iff.mpr ⟨(), _, Runs.perform_iff.mpr rfl, ?_⟩
  exact Runs.perform_iff.mpr rfl

public theorem accepts_suffix (slot : Service.Slot) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes) (cv : CertificateVerify)
    (direct : slot.retry = none) (noreq : d.request = none)
    {sk : Bytes} (hk : publicKey sk = some d.key)
    (signed : sign sk cv.algorithm (Service.signingInput slot d hello suite) [] =
      some cv.signature.items)
    (offered : (offeredSignatureAlgorithms offer).contains cv.algorithm = true) :
    let msg := cvMessage cv
    let before := session offer shared (Service.flight slot d hello msg msg)
    Runs (suffixProgram (afterCertificate d offer hello shared) d.key)
      (suffixTrace cv before) () [] := by
  have agreed := transcript_before_finished slot d offer hello shared cv direct noreq
  dsimp only at agreed ⊢
  rw [← agreed]
  have signEq := signing_transcript slot d offer hello shared direct noreq
  dsimp only at signEq
  rw [signEq] at signed
  exact checked_suffix _ _ hk signed offered rfl

private theorem extend_path {α : Type} {p : ClientComp α} {xs ys : Trace} {a : α}
    (run : Runs p xs a ys) (rest : Trace) : Runs p (xs ++ rest) a (ys ++ rest) := by
  induction run with
  | done => exact .done
  | recv m ok _ ih => exact .recv m ok ih
  | act r _ ih => exact .act r ih

@[expose] public def initialSession (d : Service.Draft) (offer : ClientHello)
    (hello : Incoming) (shared : Bytes) : Session :=
  { offer, suite, sharedSecret := shared,
    helloTranscript := Codec.encode d.offer ++ Codec.encode hello.toHandshake }

/-- An actual path of the unmodified client protocol. The premises are
bounded to earlier operations through certificate validation, plus the
signing result and offered algorithm. The incoming signature and Finished
and the final client actions are constructed here. No record-layer or
driver behavior is inferred from this protocol path. -/
public theorem accepts_handshake (slot : Service.Slot) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes) (cv : CertificateVerify)
    (shape : Shape slot d) (tag : hello.msg_type = HandshakeType.server_hello)
    {sk : Bytes} (hk : publicKey sk = some d.key)
    (signed : sign sk cv.algorithm (Service.signingInput slot d hello suite) [] =
      some cv.signature.items)
    (offered : (offeredSignatureAlgorithms offer).contains cv.algorithm = true)
    (cfg : Config) (now : Nat) (client : Hello) (build exchangeSteps certSteps : Trace)
    (built : Runs (buildClientHello cfg) build (client, Codec.encode d.offer) [])
    (noRetry : readHelloRetryRequest client hello = .ok none)
    (negotiated : Runs (readServerHello client hello) exchangeSteps
      (initialSession d offer hello shared) [])
    (extensions : readEncryptedExtensions (initialSession d offer hello shared) d.extensions =
      .ok ((initialSession d offer hello shared).record d.extensions))
    (certified : Runs (verifyServerCertificate cfg now
      ((initialSession d offer hello shared).record d.extensions) d.certificate) certSteps
      (afterCertificate d offer hello shared, d.key) []) :
    let msg := cvMessage cv
    let before := session offer shared (Service.flight slot d hello msg msg)
    let initial := initialSession d offer hello shared
    Runs (handshake cfg)
      (build ++ (.action (.send [Codec.encode d.offer]) () :: .incoming hello ::
       (exchangeSteps ++ (.action (.setReadKeys initial.serverHandshakeSecret) () ::
        .incoming d.extensions :: .incoming d.certificate :: .action .now now ::
        (certSteps ++ suffixTrace cv before))))) () [] := by
  dsimp only
  unfold handshake
  refine Runs.bind_iff.mpr ⟨_, _, extend_path built _, ?_⟩
  refine Runs.bind_iff.mpr ⟨(), _, Runs.perform_iff.mpr rfl, ?_⟩
  refine Runs.bind_iff.mpr ⟨hello, _, Runs.receive_iff.mpr ⟨List.mem_singleton.mpr tag,rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨none, _, Runs.lift_iff.mpr ⟨noRetry,rfl⟩, ?_⟩
  refine Runs.bind_iff.mpr ⟨(client,hello), _, .done, ?_⟩
  refine Runs.bind_iff.mpr ⟨_, _, extend_path negotiated _, ?_⟩
  refine Runs.bind_iff.mpr ⟨(), _, Runs.perform_iff.mpr rfl, ?_⟩
  refine Runs.bind_iff.mpr ⟨d.extensions, _,
    Runs.receive_iff.mpr ⟨List.mem_singleton.mpr shape.extensions,rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨_, _, Runs.lift_iff.mpr ⟨extensions,rfl⟩, ?_⟩
  refine Runs.bind_iff.mpr ⟨d.certificate, _, Runs.receive_iff.mpr
    ⟨List.mem_cons_of_mem _ (List.mem_singleton.mpr shape.certificate),rfl⟩,?_⟩
  have no : (d.certificate.msg_type == HandshakeType.certificate_request) = false := by
    rw [shape.certificate]; rfl
  simp only [no, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind_iff.mpr ⟨(_,d.certificate), _, .done, ?_⟩
  refine Runs.bind_iff.mpr ⟨now, _, Runs.perform_iff.mpr rfl, ?_⟩
  refine Runs.bind_iff.mpr ⟨_, _, extend_path certified _, ?_⟩
  exact accepts_suffix slot d offer hello shared cv shape.direct shape.noRequest hk signed offered

/-- The exact successful protocol trace paired with a direct server response. -/
@[expose] public def directTrace (slot : Service.Slot) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes) (cv : CertificateVerify)
    (now : Nat) (build exchangeSteps certSteps : Trace) : Trace :=
  let msg := cvMessage cv
  let before := session offer shared (Service.flight slot d hello msg msg)
  let initial := initialSession d offer hello shared
  build ++ (.action (.send [Codec.encode d.offer]) () :: .incoming hello ::
    (exchangeSteps ++ (.action (.setReadKeys initial.serverHandshakeSecret) () ::
      .incoming d.extensions :: .incoming d.certificate :: .action .now now ::
      (certSteps ++ suffixTrace cv before))))

/-- The example server sends the two-octet zero length block. The
unmodified EncryptedExtensions parser accepts it for any ClientHello. -/
public theorem empty_extensions (s : Session) (m : Handshake) (empty : m.body.items = [0,0]) :
    readEncryptedExtensions s m = .ok (s.record m) := by
  let block : opaque<0..2^16-1> := opaqueOf [] (by decide)
  have decode : decodeWhole opaque<0..2^16-1> [0,0] = .ok block := by
    rw [decodeWhole, (LawfulCodec.decodeExact_eq_some_iff _ block).mpr (by unfold block; decide +kernel)]
    rfl
  have read : readExtensions (sentExtensionTypes s.offer) .encrypted_extensions block.items =
      .ok [] := by rfl
  have valid : encryptedExtensionsAreValid s.offer [] = true := by
    simp only [encryptedExtensionsAreValid, extensionsAnswer, List.filter_nil]
    rfl
  unfold readEncryptedExtensions
  rw [empty, decode]
  simp only [Except.bind, Bind.bind, read, valid]
  rfl

/-- Client operations through the path check. There is no signature check,
Finished check, application key installation or handshake success premise. -/
public structure ThroughCertificate (cfg : Config) (now : Nat) (d : Service.Draft)
    (offer : ClientHello) (hello : Incoming) (shared : Bytes) (client : Hello)
    (build exchangeSteps certSteps : Trace) : Prop where
  built : Runs (buildClientHello cfg) build (client, Codec.encode d.offer) []
  noRetry : readHelloRetryRequest client hello = .ok none
  negotiated : Runs (readServerHello client hello) exchangeSteps
    (initialSession d offer hello shared) []
  empty : d.extensions.body.items = [0,0]
  certified : Runs (verifyServerCertificate cfg now
    ((initialSession d offer hello shared).record d.extensions) d.certificate) certSteps
    (afterCertificate d offer hello shared, d.key) []

attribute [local irreducible] sign credential secret Service.signingInput Channel.serverExchange

/-- On a selected, successfully negotiated flight, the key and signature
come from the responder itself. The trace uses exactly the CertificateVerify
and Finished passed to that responder's record protection operation. -/
public theorem accepts_response (issue : Issuer) (f : Front) (s : Site.State)
    {slot : Service.Slot} {d : Service.Draft} {offer : ClientHello} {peer : KeyShareEntry}
    {share shared : Bytes}
    (shape : Shape slot d) (en : Service.Enrolled (profile issue s.seed) d)
    (parsed : Service.Selected slot d offer peer)
    (success : Channel.serverExchange d.group peer.key_exchange.items
      ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) = some (share, shared))
    (fresh : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList)
    (tag : (f.hello slot d (s.coins.val.take 32) share).msg_type = HandshakeType.server_hello)
    (ok : Service.Negotiated slot offer d.group (s.coins.val.take 32) share
      (f.hello slot d (s.coins.val.take 32) share) suite)
    {client : Hello} {build exchangeSteps certSteps : Trace}
    (prefixRun : ThroughCertificate (profile issue s.seed).cfg epoch d offer
      (f.hello slot d (s.coins.val.take 32) share) shared client build exchangeSteps certSteps) :
    let hello := f.hello slot d (s.coins.val.take 32) share
    let out := (responder f).respond (secret s.seed) s.coins.val slot d
    ∃ cv, out = protectedReply slot d offer hello shared cv ∧ out.2 ≠ [] ∧
      Runs (handshake (profile issue s.seed).cfg)
        (directTrace slot d offer hello shared cv epoch build exchangeSteps certSteps) () [] := by
  obtain ⟨sig, signed, _, emitted⟩ := responds issue f s shape en parsed success fresh tag ok
  simp only [server] at signed
  obtain ⟨sk, cred, hs⟩ := Option.bind_eq_some_iff.mp signed
  have hk := credential_publicKey cred
  have len := (sign_valid hk hs).1
  let cv : CertificateVerify :=
    ⟨d.algorithm, opaqueOf sig ⟨Nat.zero_le _, by omega⟩⟩
  obtain ⟨_, read, _, _, _, _, found, offered, _⟩ := parsed
  refine ⟨cv, ?_, emitted, ?_⟩
  · simp only [responder, respond, read, found, success, fresh, ↓reduceIte, complete, signed,
      dite_eq_left len]
    rfl
  · exact accepts_handshake slot d offer _ shared cv shape tag hk hs
      (List.contains_iff_mem.mpr offered) _ _ _ _ _ _ prefixRun.built prefixRun.noRetry
      prefixRun.negotiated (empty_extensions _ _ prefixRun.empty) prefixRun.certified

end TlsAuthentication.Witness.Site.Direct
