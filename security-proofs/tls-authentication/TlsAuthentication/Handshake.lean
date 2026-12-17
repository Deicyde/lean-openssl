module

public import TlsAuthentication.Certificate
public import TlsAuthentication.Signature
public import TlsAuthentication.Finished
public import tls.Client
import all tls.Client
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Messages.Authentication
import all tls.Wire
import all tls.Wire.Presentation

/-! # Authentication checks on every successful path of the TLS client handshake -/

namespace TlsAuthentication

open Spec.TlsConn Spec.Tlsext Spec.TlsClient

/-- The received server authentication messages and the session at the start of the block. -/
public structure Flight where
  before : Session
  certificate : Incoming
  signature : Incoming
  finished : Incoming
  key : Spec.Keys.PublicKey
  now : Nat

namespace Flight

@[expose] public def certified (w : Flight) := w.before.record w.certificate
@[expose] public def signedSession (w : Flight) := w.certified.record w.signature
@[expose] public def completed (w : Flight) := w.signedSession.record w.finished

open Spec.Tlsext.Presentation in
/-- Exact inputs to the signature, Finished, and application traffic secret computations.
Each extension includes the handshake header and excludes record metadata. -/
public theorem transcripts (w : Flight) :
    w.certified.transcript = w.before.transcript ++ Codec.encode w.certificate.toHandshake ∧
    w.signedSession.transcript = w.certified.transcript ++ Codec.encode w.signature.toHandshake ∧
    w.completed.transcript = w.signedSession.transcript ++ Codec.encode w.finished.toHandshake := by
  simp only [certified, signedSession, completed, Session.record, Session.transcript,
    List.append_assoc, and_self]

/-- The final two actions install both application secrets from the same post-Finished session. -/
@[expose] public def install (w : Flight) : Trace :=
  [.action (.setReadKeys w.completed.serverApplicationSecret) (),
   .action (.setWriteKeys w.completed.clientApplicationSecret) ()]

/-- A contiguous suffix of the successful path, including the actions consumed by the two
effectful checks. The trace arguments connect the exact certificate, signature, and Finished. -/
@[expose] public def Checked (w : Flight) (cfg : Config) (t : Trace) : Prop :=
  w.certificate.msg_type = HandshakeType.certificate ∧
  w.signature.msg_type = HandshakeType.certificate_verify ∧
  w.finished.msg_type = HandshakeType.finished ∧
  w.finished.endsRecord = true ∧
  w.finished.body.items = expectedFinished w.signedSession ∧
  ∃ certStart sigStart clientCertificate clientFin,
    clientFinished w.completed clientCertificate = some clientFin ∧
    (.incoming w.certificate :: .action .now w.now :: certStart : Trace) <:+ t ∧
    CertificateAccepted cfg w.now w.before w.certificate w.key certStart
      (.incoming w.signature :: sigStart) ∧
    Runs (verifyServerSignature w.certified w.key w.signature) sigStart w.signedSession
      (.incoming w.finished :: .action .sendChangeCipherSpec () ::
        .action (.setWriteKeys w.completed.clientHandshakeSecret) () ::
        .action (.send (clientCertificate ++ [clientFin])) () :: w.install)

/-- For an RSA leaf, recover the concrete PSS call on the transcript through Certificate. -/
public theorem Checked.rsa {w : Flight} {cfg : Config} {t : Trace} {n e : List UInt8}
    (checked : w.Checked cfg t) (rsa : w.key = .rsa n e) :
    ∃ (cv : CertificateVerify) (d : Spec.Sha2.Variant),
      ParsedSignature w.signature cv ∧
      (offeredSignatureAlgorithms w.certified.offer).contains cv.algorithm = true ∧
      rsaPssRsaeSchemes.lookup cv.algorithm = some d ∧
      let H := Spec.Sha2.hashFunction d
      Spec.RsaVerify.pssVerify H (Spec.Modarith.os2ip n) (Spec.Modarith.os2ip e)
        (signedContent (Spec.Tls13.transcriptHash w.certified.suite w.certified.transcript))
        cv.signature.items H.L = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, verify⟩ := checked
  rw [rsa] at verify
  exact verify.rsa_signature_checked.2.2

/-- Both application key installations occur at the end of this very path. -/
public theorem Checked.installed {w : Flight} {cfg : Config} {t : Trace}
    (checked : w.Checked cfg t) : w.install <:+ t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, start, path, verify⟩ := checked
  obtain ⟨_, _, _, _, _, valid⟩ := path
  obtain ⟨pre, e₁⟩ := start
  obtain ⟨certSteps, e₂⟩ := valid.suffix
  obtain ⟨sigSteps, e₃⟩ := verify.suffix
  rw [← e₁, e₂, e₃]
  repeat first
    | exact List.suffix_refl _
    | refine List.IsSuffix.trans ?_ (List.suffix_append _ _)
    | refine List.IsSuffix.trans ?_ (List.suffix_cons _ _)

end Flight

private theorem skip {α β : Type} {p : ClientComp α} {f : α → ClientComp β}
    {xs ys t : Trace} {b : β} (h : Runs (p >>= f) xs b ys) (hs : xs <:+ t) :
    ∃ a mid, mid <:+ t ∧ Runs (f a) mid b ys := by
  obtain ⟨a, mid, h₁, h₂⟩ := Runs.bind_iff.mp h
  obtain ⟨pre, rfl⟩ := h₁.suffix
  exact ⟨a, mid, (List.suffix_append pre mid).trans hs, h₂⟩

private theorem orInternal_ok {α : Type} {x : Option α} {a : α} {xs ys : Trace}
    (h : Runs (orInternal x) xs a ys) : x = some a ∧ xs = ys := by
  cases x with
  | none => cases h
  | some v =>
    obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp h
    exact ⟨rfl, rfl⟩

/-- The executable handshake can succeed only after validating the server certificate, using
its leaf key on the next transcript, checking Finished and installing the resulting keys. -/
public theorem authentication_checks_required {cfg : Config} {t : Trace}
    (h : Runs (handshake cfg) t () []) : ∃ w : Flight, w.Checked cfg t := by
  unfold handshake at h
  -- Follow the hello exchange up to the common continuation in both retry branches.
  obtain ⟨⟨hello, clientHello⟩, _, hs, h⟩ := skip h (List.suffix_refl t)
  obtain ⟨_, _, hs, h⟩ := skip h hs
  obtain ⟨reply, _, hs, h⟩ := skip h hs
  obtain ⟨retry, _, hs, h⟩ := skip h hs
  cases retry
  case' some =>
    obtain ⟨_, _, hs, h⟩ := skip h hs
    obtain ⟨⟨_, _⟩, _, hs, h⟩ := skip h hs
    obtain ⟨_, _, hs, h⟩ := skip h hs
    obtain ⟨_, _, hs, h⟩ := skip h hs
  all_goals
    obtain ⟨_, _, hp, h⟩ := Runs.bind_iff.mp h
    obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp hp
    obtain ⟨_, _, hs, h⟩ := skip h hs
    obtain ⟨_, _, hs, h⟩ := skip h hs
    obtain ⟨_, _, hs, h⟩ := skip h hs
    obtain ⟨_, _, hs, h⟩ := skip h hs
    -- The next input can be CertificateRequest or Certificate. Preserve the trace suffix
    -- starting at the actual Certificate in either case.
    obtain ⟨msg, _, hr, chooseCert⟩ := Runs.bind_iff.mp h
    obtain ⟨ht, rfl⟩ := Runs.receive_iff.mp hr
    dsimp only at chooseCert
    split at chooseCert
    case' isTrue =>
      have hs' := (List.suffix_cons _ _).trans hs
      obtain ⟨_, _, hs', readCert⟩ := skip chooseCert hs'
      obtain ⟨cert, _, hr', toCheck⟩ := Runs.bind_iff.mp readCert
      obtain ⟨ht', rfl⟩ := Runs.receive_iff.mp hr'
      have tag : cert.msg_type = HandshakeType.certificate := List.mem_singleton.mp ht'
      have start := hs'
    case' isFalse hne =>
      have tag : msg.msg_type = HandshakeType.certificate := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        exact ht.resolve_left (fun e => hne (beq_iff_eq.mpr e))
      have start := hs
      have toCheck := chooseCert
  all_goals
    -- Retain the same clock, leaf key and updated sessions across all three checks.
    obtain ⟨_, _, hpair, clockRun⟩ := Runs.bind_iff.mp toCheck
    obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp hpair
    obtain ⟨now, certStart, hn, certRun⟩ := Runs.bind_iff.mp clockRun
    obtain rfl := Runs.perform_iff.mp hn
    obtain ⟨⟨certified, key⟩, _, hc, readCV⟩ := Runs.bind_iff.mp certRun
    obtain ⟨rfl, path⟩ := certificate_binding hc
    obtain ⟨cv, sigStart, hcv, cvRun⟩ := Runs.bind_iff.mp readCV
    obtain ⟨cvTag, rfl⟩ := Runs.receive_iff.mp hcv
    obtain ⟨signedSession, _, hv, readFin⟩ := Runs.bind_iff.mp cvRun
    obtain rfl := hv.signature_checked.1
    obtain ⟨fin, _, hfin, boundRun⟩ := Runs.bind_iff.mp readFin
    obtain ⟨finTag, rfl⟩ := Runs.receive_iff.mp hfin
    obtain ⟨_, _, hb, finRun⟩ := Runs.bind_iff.mp boundRun
    obtain ⟨boundary, rfl⟩ := hb.boundary
    obtain ⟨completed, _, hf, clientRun⟩ := Runs.bind_iff.mp finRun
    obtain ⟨ef, rfl⟩ := Runs.lift_iff.mp hf
    obtain ⟨mac, eq⟩ := finished_iff.mp ef
    cases req : completed.certificateRequest <;> simp only [req] at clientRun
    case' some =>
      obtain ⟨_, _, he, toSend⟩ := Runs.bind_iff.mp clientRun
      obtain ⟨_, rfl⟩ := orInternal_ok he
    case' none => have toSend := clientRun
  all_goals
    -- The only remaining actions are the final flight and application key installation.
    obtain ⟨_, _, hcert, makeFin⟩ := Runs.bind_iff.mp toSend
    obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp hcert
    obtain ⟨_, _, he', sendCCS⟩ := Runs.bind_iff.mp makeFin
    obtain ⟨encoded, rfl⟩ := orInternal_ok he'
    obtain ⟨_, _, hccs, writeKeys⟩ := Runs.bind_iff.mp sendCCS
    obtain rfl := Runs.perform_iff.mp hccs
    obtain ⟨_, _, hkeys, sendFlight⟩ := Runs.bind_iff.mp writeKeys
    obtain rfl := Runs.perform_iff.mp hkeys
    obtain ⟨_, _, hsend, setKeys⟩ := Runs.bind_iff.mp sendFlight
    obtain rfl := Runs.perform_iff.mp hsend
    obtain ⟨_, _, hread, hwrite⟩ := Runs.bind_iff.mp setKeys
    obtain rfl := Runs.perform_iff.mp hread
    obtain rfl := Runs.perform_iff.mp hwrite
    subst completed
    exact ⟨⟨_, _, cv, fin, key, now⟩, tag, List.mem_singleton.mp cvTag,
      List.mem_singleton.mp finTag, boundary, mac, certStart, sigStart, _, _, encoded,
      start, path, hv⟩

end TlsAuthentication
