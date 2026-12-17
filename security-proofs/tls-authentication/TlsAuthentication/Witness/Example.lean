module

public import TlsAuthentication.Witness.Deployment
public import TlsAuthentication.Witness.Spki
public import TlsAuthentication.Witness.DerWidth
import all Spec
import all GeneralNames
import all Ber
import all PathBuilding
import all NameComparison
import all Extensions
import all X509
import all X509Theorems
import all Asn1
import all Asn1Time
import all Calendar
import all CertChain
import all CertMatch
import all tls.CertificatePolicy
import all TlsAuthentication.Witness.Issuance

/-!
# Concrete certificate fields for the one-slot experiment

The same two templates serve both issuer candidates. All private keys
remain variable. The DNS name, time interval and extensions are fixed
before sampling any enrollment seed.
-/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Issuance Spec.X509
open Spec.Asn1Time (format)

@[expose] public def cn (s : Bytes) : Spec.X509.Name :=
  ⟨[[⟨[2,5,4,3], .primitive 12 s⟩]]⟩

/-- The CA name is "Site CA". The CA key can sign certificates. -/
@[expose] public def caBody : TBSCertificate :=
  { version := 2, serialNumber := 1, signature := algorithm,
    issuer := cn [83,105,116,101,32,67,65],
    validity := ⟨⟨.utc, format .utc ⟨2025,1,1,0,0,0⟩⟩, ⟨.utc, format .utc ⟨2028,1,1,0,0,0⟩⟩⟩,
    subject := cn [83,105,116,101,32,67,65], subjectPublicKeyInfo := info (Vector.replicate 32 0),
    issuerUniqueID := none, subjectUniqueID := none,
    extensions := some [⟨[2,5,29,19],true,[0x30,3,1,1,0xff]⟩,
      ⟨[2,5,29,15],true,[3,2,2,4]⟩] }

/-- A non-CA leaf with digitalSignature and the DNS SAN example.com. -/
@[expose] public def serviceBody : TBSCertificate :=
  { caBody with
    serialNumber := 2
    subject := cn Site.name
    extensions := some [⟨[2,5,29,19],true,[0x30,0]⟩,
      ⟨[2,5,29,15],true,[3,2,7,0x80]⟩,
      ⟨[2,5,29,17],false,[0x30,13,0x82,11] ++ Site.name⟩] }

@[expose] public def templates : Templates := ⟨caBody, serviceBody⟩

set_option maxHeartbeats 800000 in
private theorem root_valid (pk : Seed) :
    (body templates.root templates.root.subject pk).valid = true := by
  simp only [TBSCertificate.valid, body, info_valid]
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem leaf_valid (pk : Seed) :
    (body templates.leaf templates.root.subject pk).valid = true := by
  simp only [TBSCertificate.valid, body, info_valid]
  decide +kernel

public theorem leaf_matches (sk pk : Seed) :
    Spec.CertMatch.checkServiceIdentity
      (Spec.TlsClient.presentedIdentifiers (leaf templates sk pk)) (.dnsId Site.name) = true := by
  simp only [Spec.TlsClient.presentedIdentifiers, leaf, signTbs, Certificate.ofParts, body]
  decide +kernel

public theorem leaf_dates (sk pk : Seed) :
    Spec.CertChain.validityFailure (Spec.Calendar.DateTime.ofSeconds epoch)
      (leaf templates sk pk) = none := by
  simp only [Spec.CertChain.validityFailure, leaf, signTbs, Certificate.ofParts, body]
  decide +kernel

private theorem root_ca (sk : Seed) : Spec.CertChain.caForm (root templates sk) ≠ none := by
  have h : Spec.CertChain.caForm (root templates sk) = some .basicConstraints := by rfl
  rw [h]
  exact nofun

private theorem leaf_not_ca (sk pk : Seed) :
    Spec.CertChain.caForm (leaf templates sk pk) = none := by
  rfl

public theorem root_width (sk : Seed) : (root templates sk).encode.length = 248 := by
  unfold root
  rw [der_width]
  decide +kernel

public theorem leaf_width (sk pk : Seed) : (leaf templates sk pk).encode.length = 274 := by
  unfold leaf
  rw [der_width]
  decide +kernel

private theorem root_format (sk : Seed) : Format (root templates sk) := by
  refine ⟨?_, root_valid _⟩
  unfold root
  rw [contents_width]
  decide +kernel

private theorem leaf_format (sk pk : Seed) : Format (leaf templates sk pk) := by
  refine ⟨?_, leaf_valid _⟩
  unfold leaf
  rw [contents_width]
  decide +kernel

private theorem root_not_target (sk : Seed) :
    Spec.CertMatch.checkServiceIdentity (Spec.TlsClient.presentedIdentifiers (root templates sk))
      (.dnsId Site.name) = false := by
  simp only [Spec.TlsClient.presentedIdentifiers, root, signTbs, Certificate.ofParts, body]
  decide +kernel

public theorem checks (derive : Derive) : Issuance.Checks templates derive where
  rootFormat := fun s => root_format (derive s)
  leafFormat := fun s pk _ => leaf_format (derive s) pk
  authority := fun s => root_ca (derive s)
  endpoint := fun s pk _ => leaf_not_ca (derive s) pk
  notTarget := fun s => root_not_target (derive s)
  issuerName := by decide +kernel

@[expose] public def issuer (derive : Derive) := Direct.issuedSite templates templates derive

/-- Both candidates use the same fixed-width fields. -/
public theorem widths (derive : Derive) : CertificateWidths (issuer derive) 248 274 where
  rootBound := by decide
  leafBound := by decide
  lengths := by
    intro seed _
    unfold chain issuer Direct.issuedSite selectIssuer selectCandidate
    split <;> exact ⟨root_width _,leaf_width _ _⟩

/-- The decoder sees an in-date, name-matching leaf for every enrollment.
This checks the leaf directly and leaves full path validation to the client. -/
public theorem identity (derive : Derive) (s : Bytes) :
    ∃ c, Spec.X509.decode (chain (issuer derive) s).leaf = some c ∧
      Spec.CertChain.validityFailure (Spec.Calendar.DateTime.ofSeconds epoch) c = none ∧
      Spec.CertMatch.checkServiceIdentity (Spec.TlsClient.presentedIdentifiers c)
        (.dnsId Site.name) = true := by
  let pk := Spec.Ed25519.publicKey (half s 32)
  have valid (sk : Seed) := leaf_format sk pk
  unfold chain issuer Direct.issuedSite selectIssuer selectCandidate
  split
  · exact ⟨_, decode_leaf templates _ pk (valid (derive (half s 0))), leaf_dates _ _, leaf_matches _ _⟩
  · exact ⟨_, decode_leaf templates _ pk (valid (half s 0)), leaf_dates _ _, leaf_matches _ _⟩

public theorem dates (derive : Derive) : Ledger.InDate (issuer derive) := by
  obtain ⟨c, read, current, _⟩ := identity derive (List.replicate 64 0)
  exact ⟨_, List.length_replicate, c, read, current⟩

open Conditional Composition Calibration Spec.TlsConn
attribute [local irreducible] law key secret sign credential publicKey Game.HostUse

/-- The template checks leave only separation in Direct.IssuerChecks. -/
public theorem ca {derive : Derive}
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s)) :
    Direct.IssuerChecks templates templates derive :=
  ⟨checks id, checks derive, apart⟩

/-- A joint enrollment witness. The fallback pair is used here only for
counting, key separation and policy, with no claim of CA secrecy. -/
public theorem enrollment_exists (bound : KeySampling.PreimageBound) :
    ∃ derive : Derive, CertificateWidths (issuer derive) 248 274 ∧ Ledger.InDate (issuer derive) ∧
      ∀ r : Responder,
        let d := deployment (issuer derive) r
        Registered d (enrollment (issuer derive)) ∧
        IndependentCoins d (plan (issuer derive) r) (enrollment (issuer derive)) ∧
        RandomizedEnrollment d (enrollment (issuer derive)) ∧
        TrustPolicy d.game (enrollment (issuer derive)).book := by
  obtain ⟨pair⟩ := KeySampling.exists_backups bound
  let derive := KeySampling.backup pair
  have checked := ca (KeySampling.distinct pair)
  have valid := Direct.inventory checked
  refine ⟨derive, widths derive, dates derive, fun r => ?_⟩
  exact ⟨registered _ r (leaf_key _ valid), independent _ r,
    randomized _ r (KeySampling.service bound) (Direct.roots bound checked), trust _ r valid⟩

variable {derive : Derive} {f : Direct.Front} {width : Nat}
  {v : VerifiedImplementation (deployment (issuer derive) (Direct.responder f)).address}

public theorem operational (h : Direct.Execution (issuer derive) f v width) :
    Direct.Operational (issuer derive) f v 248 274 width :=
  ⟨h, widths derive⟩

/-- For a fixed front end, backup and verified client, the eight game
assumptions are used only after the enrollment and execution obligations. -/
public theorem realizable (bound : KeySampling.PreimageBound)
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (h : Direct.Execution (issuer derive) f v width)
    (games : Direct.Eight (issuer derive) f) :
    Realizable (deployment (issuer derive) (Direct.responder f))
      (plan (issuer derive) (Direct.responder f)) (enrollment (issuer derive)) v :=
  Direct.realizable_from_templates bound (ca apart) (operational h) games

/-- Same certificate bytes, same front end, same implementation and same
eight games. Only the issuance record has an effective revocation. -/
public theorem revoked_site (derive : Derive) (f : Direct.Front)
    (v : VerifiedImplementation (deployment (issuer derive) (Direct.responder f)).address)
    (games : Direct.Eight (issuer derive) f) :
    let d := deployment (issuer derive) (Direct.responder f)
    let p := plan (issuer derive) (Direct.responder f)
    let en := Ledger.sampler (issuer derive) (some epoch)
    Primitives d p en resources errors ∧ ¬ Realizable d p en v :=
  Ledger.revoked_counterpart _ _ v (dates derive) ((Direct.games_iff _ _).mp games)

end TlsAuthentication.Witness.Site.Example
