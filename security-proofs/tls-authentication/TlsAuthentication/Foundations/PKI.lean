module

public import TlsAuthentication.Foundations.Oracle
public import tls.CertificatePolicy
public import Signature

/-!
# Trust-store provenance, issuance policy and a separate CA signature game

The authority snapshot is fixed on the joint tape before any network interaction.
No definition here consults a TLS run, a client verdict or a matching peer. This is
a static issuance model. The adversary gets all recorded certificates and all TLS
credentials but has no online CA issuance oracle.
-/

namespace TlsAuthentication.Foundations
open Targets

/-- A CA operation, including the exact received certificate encodings. The names
are independently approved service identifiers. Revocation times are in seconds. -/
public structure Issuance where
  issuer : Bytes
  child : Bytes
  names : List Bytes
  revokedAt : Option Nat

/-- All issuances by registered authorities, including self-signatures. A certificate
for an intermediate can be absent from the client's trust store and the public input. -/
public structure Authority where
  roots : List Bytes
  intermediates : List Bytes
  issued : List Issuance

namespace Authority

@[expose] public def issuers (ca : Authority) : List Bytes := ca.roots ++ ca.intermediates

/-- Finite provenance prevents a cycle of CA records from establishing trust. -/
public inductive Rooted (ca : Authority) : Bytes → Prop where
  | root {raw} (h : raw ∈ ca.roots) : Rooted ca raw
  | delegate {e : Issuance} (h : e ∈ ca.issued) (known : e.child ∈ ca.intermediates)
      (parent : Rooted ca e.issuer) : Rooted ca e.child

@[expose] public def keyOf (cert : Spec.X509.Certificate) : Option Key :=
  Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo

/-- The grant must already exist for every approved identity. Check the scope of
the deployed name matcher separately on this finite issuance corpus, including
its behavior on partial wildcards. A live matching grant cannot silently rely
on revocation checking, which the upstream client does not perform. -/
@[expose] public def InScope (p : PublicInput) (e : Issuance) (c : Spec.X509.Certificate) : Prop :=
  Spec.CertChain.validityFailure (Spec.Calendar.DateTime.ofSeconds p.epoch) c = none →
    (∀ name ∈ e.names, ∃ k, keyOf c = some k ∧ p.Allows name k) ∧
    (Spec.CertMatch.checkServiceIdentity (Spec.TlsClient.presentedIdentifiers c)
      (.dnsId p.cfg.host) = true → p.cfg.host ∈ e.names) ∧
    (Spec.CertChain.caForm c ≠ none ∨ p.cfg.host ∈ e.names →
      ∀ whenRevoked, e.revokedAt = some whenRevoked → p.epoch < whenRevoked)

/-- Each real issuer operation must verify under a registered key. Any child
capable of acting as a CA must itself be registered, regardless of whether it
will be sent by a peer. Name approval is required even for a certificate that
could be presented directly as a leaf despite also being a CA. -/
@[expose] public def IssuedCorrectly (ca : Authority) (p : PublicInput) (e : Issuance) : Prop :=
  e.issuer ∈ ca.issuers ∧
  ∃ issuer child, Spec.X509.decode e.issuer = some issuer ∧ Spec.X509.decode e.child = some child ∧
    Spec.X509.namesMatch issuer.tbsCertificate.subject child.tbsCertificate.issuer = true ∧
    child.algorithmsMatch = true ∧
    Spec.Keys.certificateSignedBy issuer.tbsCertificate.subjectPublicKeyInfo child = true ∧
    (Spec.CertChain.caForm child ≠ none → e.child ∈ ca.issuers) ∧ InScope p e child

/-- Message identity is the issuer key and the actual TBS octets. A different
outer BER encoding or a second valid signature on that input is not a new message. -/
@[expose] public def Signed (ca : Authority) (k : Key) (tbs : Bytes) : Prop :=
  ∃ e ∈ ca.issued, ∃ issuer child,
    Spec.X509.decode e.issuer = some issuer ∧ keyOf issuer = some k ∧
    Spec.X509.decode e.child = some child ∧ child.tbsOctets = tbs

/-- The circuit need only produce one certificate verifying under any registered
CA on an unissued input. It need not build a chain or perform a handshake. -/
@[expose] public def Forgery (ca : Authority) (raw : Bytes) : Prop :=
  ∃ der ∈ ca.issuers, ∃ issuer k child,
    Spec.X509.decode der = some issuer ∧ keyOf issuer = some k ∧
    Spec.X509.decode raw = some child ∧ child.algorithmsMatch = true ∧
    Spec.Keys.certificateSignedBy issuer.tbsCertificate.subjectPublicKeyInfo child = true ∧
    ¬ ca.Signed k child.tbsOctets

/-- All issuer and issued certificate bytes are available as auxiliary input.
No CA private key or additional signature is provided. -/
@[expose] public def publicBits (ca : Authority) : Circuit.Bits :=
  Circuit.vectorBits Circuit.octets ca.roots ++
  Circuit.vectorBits Circuit.octets ca.intermediates ++
  Circuit.vectorBits (fun e => Circuit.octets e.issuer ++ Circuit.octets e.child) ca.issued

end Authority

variable {Ω S A : Type}

/-- A fixed trust store, registered issuers with separate signing keys, and
correct issuance on the support of the deployment law. The issuance ledger
and approved names must come from the CA, not a transcript of client checks. -/
@[expose] public def TrustPolicy (g : Game Ω S A) (ca : Ω → Authority) : Prop :=
  ∀ ω, g.law.support ω →
    let p := g.publicInput ω
    let book := ca ω
    p.cfg.anchors = book.roots ∧
    (∀ root ∈ book.roots, ∃ e ∈ book.issued, e.issuer = root ∧ e.child = root) ∧
    (∀ raw ∈ book.issuers, book.Rooted raw ∧
      ∃ cert k, Spec.X509.decode raw = some cert ∧ Authority.keyOf cert = some k ∧
        Spec.CertChain.caForm cert ≠ none ∧ g.server.credential (g.initial ω) k = none ∧
        ∀ d ∈ p.directory, d.key ≠ k) ∧
    (∀ e ∈ book.issued, book.IssuedCorrectly p e)

/-- The CA challenge deliberately exposes even the target server's long-term
TLS credential. The same key may not be used as a CA key under TrustPolicy. -/
@[expose] public def authorityInput (g : Game Ω S A) (ca : Ω → Authority) (ω : Ω) :
    Circuit.Bits :=
  let p := g.publicInput ω
  Circuit.initialBits p ++ (ca ω).publicBits ++
  Circuit.vectorBits (fun d => match g.server.credential (g.initial ω) d.key with
    | none => [false]
    | some secret => true :: Circuit.octets secret) p.directory

/-- Multi-issuer signature integrity for a pre-issued corpus. The terminal
left payload is the candidate certificate. Earlier oracle calls yield no
information. The protocol reduction must pay for simulation and extraction
in the supplied circuit limit, including selection of a fresh edge. -/
@[expose] public def AuthorityIntegrity (g : Game Ω S A) (ca : Ω → Authority)
    (l : Limits) (epsilon : Rat) : Prop :=
  ∀ player, Oracle.Eligible l player →
    g.law.probability (fun ω =>
      let move := (Oracle.run player (authorityInput g ca ω) (fun _ _ => ((), [])) ()).2
      (ca ω).Forgery move.left) ≤ epsilon

end TlsAuthentication.Foundations
