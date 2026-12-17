module

public import TlsAuthentication.Execution
public import tls.Messages.Authentication
import all tls.Messages.Authentication
import all tls.ClientComp
import all tls.Messages.Session

/-!
# Certificate validation and leaf-key binding

The witness ties the key returned to the handshake to the first parsed certificate. It also
retains the exact segment of the action trace used by the configured path and identity checks.
-/

namespace TlsAuthentication

open Spec.TlsConn Spec.Tlsext Spec.TlsClient

/-- Public name for the client's internal certificate-list decoder. -/
public def parseServerCertificates (s : Session) (msg : Handshake) :
    Except AlertDescription (List Spec.X509.Certificate) :=
  readCertificateEntries (sentExtensionTypes s.offer) msg.body.items

/-- Public name for the client's internal certificate-validation randomness interface. -/
public def pathDraws : Spec.CertChain.Draws ClientComp := certificateDraws

/-- The wire body parsed to a nonempty certificate list, its leaf supplied `key`, and the
client's certificate policy accepted this leaf at the configured host and the supplied time. -/
@[expose] public def CertificateAccepted (cfg : Config) (now : Nat) (s : Session) (msg : Handshake)
    (key : Spec.Keys.PublicKey) (xs ys : Trace) : Prop :=
  ∃ leaf others chain,
    parseServerCertificates s msg = .ok (leaf :: others) ∧
    Spec.Keys.publicKey leaf.tbsCertificate.subjectPublicKeyInfo = some key ∧
    Runs (serverCertificatePath pathDraws (cfg.anchors.filterMap Spec.X509.decode)
      others leaf (Spec.Calendar.DateTime.ofSeconds now) (.dnsId cfg.host)) xs (.ok chain) ys

/-- Acceptance records this very message and returns the public key of the validated leaf.
The conclusion uses the specification's own certificate policy, including its deviations. -/
public theorem certificate_binding {cfg : Config} {now : Nat} {s after : Session}
    {msg : Handshake} {key : Spec.Keys.PublicKey} {xs ys : Trace}
    (h : Runs (verifyServerCertificate cfg now s msg) xs (after, key) ys) :
    after = s.record msg ∧ CertificateAccepted cfg now s msg key xs ys := by
  unfold verifyServerCertificate at h
  obtain ⟨entries, t, hEntries, h⟩ := Runs.bind_iff.mp h
  obtain ⟨hParsed, rfl⟩ := Runs.lift_iff.mp hEntries
  cases entries with
  | nil => cases h
  | cons leaf others =>
    obtain ⟨result, u, hPath, h⟩ := Runs.bind_iff.mp h
    obtain ⟨chain, v, hResult, h⟩ := Runs.bind_iff.mp h
    obtain ⟨hResult, rfl⟩ := Runs.lift_iff.mp hResult
    cases result with
    | error => cases hResult
    | ok path =>
      split at h <;> cases h
      exact ⟨rfl, leaf, others, path, hParsed, by assumption, hPath⟩

end TlsAuthentication
