module

public import TlsAuthentication.Witness.Selection
public import X509Theorems
import all Asn1
import all X509
import all PublicKey
import all Signature
import all Algorithms.Keys
import all Algorithms.Signatures
import all Algorithms.Hashes
import all MlDsa
import all SlhDsa
import all CertChain
import all tls.CertificatePolicy

/-!
# Constructing X.509 certificates for two-candidate Ed25519 issuance

Both the root and the leaf are signed over their own DER TBSCertificate bytes.
The template supplies policy and format fields. The constructor supplies the
algorithm identifiers, public keys, issuer names and actual signature bytes.
-/

namespace TlsAuthentication.Witness.Site.Issuance
open Targets Foundations Spec.X509

public abbrev Seed := Vector UInt8 32
public abbrev Derive := Seed → Seed

@[expose] public def algorithm : AlgorithmIdentifier := ⟨[1,3,101,112], none⟩

@[expose] public def info (pk : Seed) : SubjectPublicKeyInfo :=
  ⟨algorithm, ⟨0, pk.toList⟩, true, true⟩

private theorem recover {n : Nat} (v : Vector UInt8 n) :
    Spec.Keys.vector? n v.toList = some v := by
  unfold Spec.Keys.vector?
  rw [dite_eq_left Vector.length_toList]
  exact congrArg some (Vector.toList_inj.mp (by simp))

private theorem last_mask (b : UInt8) : b &&& (0xff <<< (0 : UInt8)) = b := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_and]
  change b.toBitVec &&& BitVec.allOnes 8 = b.toBitVec
  exact BitVec.and_allOnes

private theorem key_octets (bs : Bytes) : Spec.Keys.keyOctets ⟨0,bs⟩ = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil =>
      change [b &&& (0xff <<< (0 : UInt8))] = [b]
      rw [last_mask]
    | cons b' bs => exact congrArg (List.cons b) ih

public theorem read_key (pk : Seed) : Spec.Keys.publicKey (info pk) = some (.ed25519 pk) := by
  change (Spec.Keys.vector? 32 (Spec.Keys.keyOctets ⟨0,pk.toList⟩)).map
    Spec.Keys.PublicKey.ed25519 = _
  rw [key_octets, recover]
  rfl

private theorem verify (pk : Seed) (msg : Bytes) (sig : Vector UInt8 64) :
    Spec.Keys.verifySignature algorithm (.ed25519 pk) msg ⟨0,sig.toList⟩ =
      Spec.Ed25519.signatureIsValid pk msg sig := by
  have oid : Spec.Algorithms.SignatureAlgorithm.ofOid? algorithm.algorithm =
      some .ed25519 := by decide +kernel
  unfold Spec.Keys.verifySignature Spec.Keys.verifySignatureWith Spec.Keys.signatureFitsKey
  rw [oid]
  change (Spec.Keys.vector? 64 sig.toList).any (Spec.Ed25519.signatureIsValid pk msg) = _
  rw [recover]
  rfl

/-- Sign precisely the bytes that the X.509 decoder recovers as tbsOctets. -/
@[expose] public def signTbs (sk : Seed) (tbs : TBSCertificate) : Certificate :=
  Certificate.ofParts tbs algorithm ⟨0, (Spec.Ed25519.signature sk tbs.toTlv.encode).toList⟩

public theorem signed (sk : Seed) (tbs : TBSCertificate) :
    Spec.Keys.certificateSignedBy (info (Spec.Ed25519.publicKey sk)) (signTbs sk tbs) = true := by
  unfold Spec.Keys.certificateSignedBy Spec.Keys.certificateSignedByWith
  rw [read_key]
  exact (verify _ _ _).trans (Spec.Ed25519.signatureIsValid_signature sk tbs.toTlv.encode)


/-- Canonical BIT STRINGs have no discarded bits. -/
private theorem bits_valid (xs : Bytes) : (Spec.Asn1.BitString.mk 0 xs).valid = true := by
  unfold Spec.Asn1.BitString.valid Spec.Asn1.bitStringOk
  cases h : xs.getLast? <;> simp [Spec.Asn1.maxUnusedBits, Nat.mod_one]

public structure Templates where
  root : TBSCertificate
  leaf : TBSCertificate

/-- Both certificates use the root subject as their issuer. Existing signature
and key fields from the templates are overwritten before DER serialization. -/
@[expose] public def body (t : TBSCertificate) (issuer : Spec.X509.Name) (pk : Seed) :
    TBSCertificate :=
  {t with signature := algorithm, issuer, subjectPublicKeyInfo := info pk}

@[expose] public def root (t : Templates) (sk : Seed) : Certificate :=
  signTbs sk (body t.root t.root.subject (Spec.Ed25519.publicKey sk))

@[expose] public def leaf (t : Templates) (sk pk : Seed) : Certificate :=
  signTbs sk (body t.leaf t.root.subject pk)

/-- Only DER size and validity of the inner certificate data require a
template check. Neither signature verification nor decoding is a premise. -/
public structure Format (c : Certificate) : Prop where
  length : c.toTlv.contents.length < UInt8.size ^ Spec.Asn1.maxLengthOctets
  fields : c.tbsCertificate.valid = true

private theorem valid (sk : Seed) (t : TBSCertificate) (issuer : Spec.X509.Name) (pk : Seed)
    (h : Format (signTbs sk (body t issuer pk))) :
    (signTbs sk (body t issuer pk)).Valid := by
  refine ⟨h.length,h.fields,?_,?_,rfl,?_⟩
  · change algorithm.valid = true
    decide +kernel
  · exact bits_valid _
  · change decide ((Spec.Asn1.encodeOid algorithm.algorithm).length ≤ 586) = true
    decide +kernel

/-- Both signature identifiers agree because the CA itself supplies them. -/
private theorem matches_alg (sk : Seed) (t : TBSCertificate) (issuer : Spec.X509.Name) (pk : Seed) :
    (signTbs sk (body t issuer pk)).algorithmsMatch = true := by rfl

public theorem decode_root (t : Templates) (sk : Seed) (h : Format (root t sk)) :
    Spec.X509.decode (root t sk).encode = some (root t sk) :=
  Spec.X509.decode_encode _ (valid sk t.root t.root.subject (Spec.Ed25519.publicKey sk) h)

public theorem decode_leaf (t : Templates) (sk pk : Seed) (h : Format (leaf t sk pk)) :
    Spec.X509.decode (leaf t sk pk).encode = some (leaf t sk pk) :=
  Spec.X509.decode_encode _ (valid sk t.leaf t.root.subject pk h)

/-- Non-Ed25519 requests are outside this site's service-key family. They
receive the CA root but no endpoint certificate. -/
@[expose] public def issue (t : Templates) (derive : Derive) : Issuer :=
  fun s service =>
    let sk := derive s
    ⟨(root t sk).encode, match service with
      | .ed25519 pk => (leaf t sk pk).encode
      | _ => []⟩

@[expose] public def candidate (t : Templates) (derive : Derive) : Candidate :=
  ⟨fun s => Spec.Ed25519.publicKey (derive s), issue t derive⟩

/-- Only the selected key pairs need a policy-valid leaf. The root's
parseability applies before candidate selection. -/
public structure Checks (t : Templates) (derive : Derive) : Prop where
  rootFormat : ∀ s, Format (root t (derive s))
  leafFormat : ∀ s pk, pk ≠ Spec.Ed25519.publicKey (derive s) → Format (leaf t (derive s) pk)
  authority : ∀ s, Spec.CertChain.caForm (root t (derive s)) ≠ none
  endpoint : ∀ s pk, pk ≠ Spec.Ed25519.publicKey (derive s) →
    Spec.CertChain.caForm (leaf t (derive s) pk) = none
  notTarget : ∀ s, Spec.CertMatch.checkServiceIdentity
    (Spec.TlsClient.presentedIdentifiers (root t (derive s))) (.dnsId Site.name) = false
  issuerName : Spec.X509.namesMatch t.root.subject t.root.subject = true

variable (t : Templates) (derive : Derive)

public theorem binds (checks : Checks t derive) : (candidate t derive).Binds := by
  intro s service _
  exact ⟨root t (derive s), decode_root t _ (checks.rootFormat s),
    read_key (Spec.Ed25519.publicKey (derive s))⟩


/-- A decoded inventory is constructed directly from the two signed DER
certificates. The caller supplies only the template checks and key separation. -/
public def issued_inventory (checks : Checks t derive) (s pk : Seed)
    (apart : pk ≠ Spec.Ed25519.publicKey (derive s)) :
    Inventory (issue t derive s (.ed25519 pk)) (.ed25519 pk) where
  root := root t (derive s)
  leaf := leaf t (derive s) pk
  ca := .ed25519 (Spec.Ed25519.publicKey (derive s))
  readRoot := decode_root t _ (checks.rootFormat s)
  readLeaf := decode_leaf t _ pk (checks.leafFormat s pk apart)
  caKey := read_key (Spec.Ed25519.publicKey (derive s))
  serviceKey := read_key pk
  separate := fun eq => apart (Spec.Keys.PublicKey.ed25519.inj eq)
  authority := checks.authority s
  endpoint := checks.endpoint s pk apart
  notTarget := checks.notTarget s
  selfName := checks.issuerName
  leafName := checks.issuerName
  selfAlg := matches_alg (derive s) t.root t.root.subject (Spec.Ed25519.publicKey (derive s))
  leafAlg := matches_alg (derive s) t.leaf t.root.subject pk
  selfSig := signed (derive s) (body t.root t.root.subject (Spec.Ed25519.publicKey (derive s)))
  leafSig := signed (derive s) (body t.leaf t.root.subject pk)

/-- Use the two halves of the existing enrollment seed without any rejection
or resampling. Candidate selection supplies the separation hypothesis. -/
public def inventory (checks : Checks t derive) : (candidate t derive).InventoryWhenApart := by
  intro seed _ apart
  exact issued_inventory t derive checks (half seed 0) (Spec.Ed25519.publicKey (half seed 32))
    (fun eq => apart (congrArg Spec.Keys.PublicKey.ed25519 eq))

/-- Two distinct candidates supply the complete inventory for the chosen CA. -/
public def selected (other : Templates) (deriveOther : Derive)
    (checks : Checks t derive) (otherChecks : Checks other deriveOther)
    (apart : ∀ s, Spec.Ed25519.publicKey (derive s) ≠ Spec.Ed25519.publicKey (deriveOther s)) :
    InventoryFor (selectIssuer (candidate t derive) (candidate other deriveOther)) :=
  select_inventory (a := candidate t derive) (b := candidate other deriveOther) apart
    (inventory t derive checks) (inventory other deriveOther otherChecks)

end TlsAuthentication.Witness.Site.Issuance
