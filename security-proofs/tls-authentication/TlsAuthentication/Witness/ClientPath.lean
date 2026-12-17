module

public import TlsAuthentication.Witness.PublicFront
import all tls.Wire
import all Endian
import all Block
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Messages.Extensions
import all TlsAuthentication.Witness.Issuance
import all TlsAuthentication.Witness.Example
import all Spec
import all tls.Messages.Authentication
import all tls.Messages.Session
import all tls.ClientComp
import all tls.CertificatePolicy
import all CertChain
import all PathBuilding
import all OpenSslOidRegistry
import all OpenSslOidTable
import all Extensions
import all NameComparison
import all GeneralNames
import all Init.Data.String.Defs
import all Init.Data.List.SplitOn.Basic
import all NameConstr
import all Resources
import all PublicKey
import all Signature
import all Algorithms.Keys
import all Algorithms.Signatures
import all Algorithms.Hashes
import all X509
import all Asn1
import all Ber
import all Asn1Time
import all Calendar
import all CertMatch

/-!
# Actual certificate path accepted by the original client
-/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Issuance Spec.X509 Spec.CertChain Spec.TlsClient Spec.TlsConn

local notation "now" => Spec.Calendar.DateTime.ofSeconds epoch

private theorem root_dates (sk : Seed) : validityFailure now (root templates sk) = none := by
  simp only [validityFailure, root, signTbs, Certificate.ofParts, body]
  decide +kernel

private theorem no_draws (c : Spec.X509.Certificate) (es : List Extension)
    (same : c.tbsCertificate.extensions = some es)
    (h : es.takeWhile (fun e => Spec.OpenSslOidRegistry.knownOid e.extnID) = es) :
    drawsOnRead c = false := by
  simp only [drawsOnRead, same, Option.getD_some, h, Nat.lt_irrefl, decide_false, Bool.false_and]

private theorem read_root (sk : Seed) : drawsOnRead (root templates sk) = false :=
  no_draws _ (caBody.extensions.getD []) rfl (by decide +kernel)

private theorem read_leaf (sk pk : Seed) : drawsOnRead (leaf templates sk pk) = false :=
  no_draws _ (serviceBody.extensions.getD []) rfl (by decide +kernel)

private theorem ca_extensions (c : Spec.X509.Certificate)
    (h : c.tbsCertificate.extensions = caBody.extensions) : extensionsDecode c = true := by
  simp only [extensionsDecode, extension?, h]
  decide +kernel

private theorem leaf_extensions (c : Spec.X509.Certificate)
    (h : c.tbsCertificate.extensions = serviceBody.extensions) : extensionsDecode c = true := by
  simp only [extensionsDecode, extension?, h]
  decide +kernel

private theorem ext_root (sk : Seed) : extensionsDecode (root templates sk) = true :=
  ca_extensions _ rfl

private theorem ext_leaf (sk pk : Seed) : extensionsDecode (leaf templates sk pk) = true :=
  leaf_extensions _ rfl

private theorem root_key (sk : Seed) :
    Spec.Keys.publicKey (root templates sk).tbsCertificate.subjectPublicKeyInfo =
      some (.ed25519 (Spec.Ed25519.publicKey sk)) := read_key _

private theorem service_key (sk pk : Seed) :
    Spec.Keys.publicKey (leaf templates sk pk).tbsCertificate.subjectPublicKeyInfo =
      some (.ed25519 pk) := read_key _

private theorem fit (sk pk : Seed) :
    signatureFitsIssuer (root templates sk) (leaf templates sk pk) = true := by
  unfold signatureFitsIssuer
  rw [root_key]
  rfl

private theorem issued (sk pk : Seed) : likelyIssued (root templates sk) (leaf templates sk pk) = true := by
  unfold likelyIssued
  rw [ext_root, ext_leaf, fit]
  have same : namesMatch (root templates sk).tbsCertificate.subject
      (leaf templates sk pk).tbsCertificate.issuer = true := (checks id).issuerName
  rw [same]
  have no : ((root templates sk).tbsCertificate.serialNumber ==
      (leaf templates sk pk).tbsCertificate.serialNumber) = false := by rfl
  rw [no, Bool.and_false]
  rfl

private theorem self_ca (sk : Seed) : selfSigned (root templates sk) = true := by
  unfold selfSigned signatureFitsIssuer
  rw [ext_root, root_key]
  have same : selfIssued (root templates sk) = true := (checks id).issuerName
  rw [same]
  rfl

private theorem not_self (sk pk : Seed) : selfSigned (leaf templates sk pk) = false := by
  unfold selfSigned
  rw [ext_leaf]
  have diff : selfIssued (leaf templates sk pk) = false := by
    simp only [selfIssued, leaf, signTbs, Certificate.ofParts, body]
    decide +kernel
  rw [diff]
  rfl

private theorem no_draw {c : Spec.X509.Certificate} (x : Copy) (h : drawsOnRead c = false) :
    recordRead x c = pure () := by
  funext keys
  simp only [recordRead, h, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem best (sk pk : Seed) :
    bestIssuer now (likelyIssued · (leaf templates sk pk))
      [(.anchor (root templates sk),root templates sk)] none = pure (some (root templates sk)) := by
  rw [bestIssuer, no_draw _ (read_root _)]
  simp only [pure_bind, issued, root_dates, Option.isNone_none, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]

private theorem extend_one (sk pk : Seed) :
    Spec.CertChain.extend now [root templates sk] [] (maxDepth + 2) [leaf templates sk pk] false =
      pure (some [root templates sk,leaf templates sk pk]) := by
  have same : namesMatch (root templates sk).tbsCertificate.subject
      (leaf templates sk pk).tbsCertificate.issuer = true := (checks id).issuerName
  rw [Spec.CertChain.extend]
  simp only [List.length_cons, List.length_nil, show ¬maxDepth < 0+1 by decide,
    List.filter_cons, same, List.filter_nil, List.map_cons, List.map_nil, best, pure_bind,
    self_ca, not_self, Bool.false_eq_true, ↓reduceIte]

public theorem build_two (sk pk : Seed) :
    buildPathWithDraws now [root templates sk] [] (leaf templates sk pk) =
      (some [leaf templates sk pk,root templates sk],0) := by
  unfold buildPathWithDraws
  rw [no_draw _ (read_leaf _ _), pure_bind, extend_one]
  rfl

private theorem strong (pk : Seed) : keyStrongEnough (info pk) = true := by
  unfold keyStrongEnough
  rw [read_key]

private theorem purpose_root (sk : Seed) : serverPurpose true (root templates sk) = true := by
  rfl

private theorem purpose_leaf (sk pk : Seed) : serverPurpose false (leaf templates sk pk) = true := by
  rfl

private theorem explicit_no (pk : Seed) : Spec.Keys.explicitParameters (info pk) = false := by
  rfl

private theorem app (sk pk : Seed) : clientChecks (.dnsId Site.name)
    [leaf templates sk pk, root templates sk] = none := by
  have ks : keyStrongEnough (root templates sk).tbsCertificate.subjectPublicKeyInfo = true :=
    strong _
  have weak : signatureWeak (leaf templates sk pk) = false := by rfl
  simp only [clientChecks, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil,
    List.length_cons, List.length_nil, weak, ks, List.head?_cons, Option.all_some, leaf_matches,
    Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_or, ↓reduceIte]
  rfl

private theorem extension_checks (sk pk : Seed) :
    checkExtensions serverPurpose [leaf templates sk pk, root templates sk] = none := by
  have e1 : Spec.Keys.explicitParameters (leaf templates sk pk).tbsCertificate.subjectPublicKeyInfo =
      false := explicit_no _
  have e2 : Spec.Keys.explicitParameters (root templates sk).tbsCertificate.subjectPublicKeyInfo =
      false := explicit_no _
  simp only [checkExtensions, List.zipIdx_cons, List.zipIdx_nil, List.findSome?_cons,
    List.findSome?_nil, service_key, root_key, e1, e2]
  rfl

private theorem unconstrained (c a : Spec.X509.Certificate)
    (same : selfIssued a = true)
    (absent : extension? a.tbsCertificate .nameConstraints = none) :
    checkNameConstraints [c,a] = none := by
  simp only [checkNameConstraints, List.zipIdx_cons, List.zipIdx_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.findSome?_cons, List.findSome?_nil, same]
  simp only [List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.findSome?_cons, List.findSome?_nil, absent]
  rfl

private theorem names (sk pk : Seed) :
    checkNameConstraints [leaf templates sk pk, root templates sk] = none :=
  unconstrained _ _ (checks id).issuerName rfl

private theorem resources (sk pk : Seed) :
    checkResources [leaf templates sk pk, root templates sk] = none := by
  rfl

variable (draws : Spec.CertChain.Draws ClientComp)
private theorem issuer_signs (sk pk : Seed) :
    Spec.Keys.certificateSignedByWith draws.verifyEcdsa
      (root templates sk).tbsCertificate.subjectPublicKeyInfo (leaf templates sk pk) =
      ClientComp.pure true := by
  have ok := Issuance.signed sk (body templates.leaf templates.root.subject pk)
  unfold Spec.Keys.certificateSignedBy Spec.Keys.certificateSignedByWith at ok
  unfold Spec.Keys.certificateSignedByWith
  rw [root_key]
  rw [read_key] at ok
  exact congrArg ClientComp.pure ok

private theorem signatures (sk pk : Seed) :
    checkSignaturesAndTimes draws now
      [leaf templates sk pk, root templates sk] = ClientComp.pure none := by
  unfold checkSignaturesAndTimes
  have last : [leaf templates sk pk, root templates sk].getLast? = some (root templates sk) := rfl
  have issuers : (issuedBy [leaf templates sk pk, root templates sk]).reverse =
      [(leaf templates sk pk,root templates sk)] := rfl
  have alg : (leaf templates sk pk).algorithmsMatch = true := by rfl
  simp only [last, issuers,
    checkSignaturesAndTimes.go, issuer_signs, alg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change (match validityFailure now (leaf templates sk pk) with
    | some f => ClientComp.pure (some f)
    | none => ClientComp.pure none) = _
  rw [leaf_dates]

private theorem valid_two (sk pk : Seed) :
    validatePath draws serverPurpose (clientChecks (.dnsId Site.name)) now
      [leaf templates sk pk,root templates sk] = ClientComp.pure none := by
  unfold validatePath
  rw [extension_checks, app]
  simp only [signatures]
  change ClientComp.pure (checkNameConstraints [leaf templates sk pk,root templates sk] <|>
    checkResources [leaf templates sk pk,root templates sk]) = _
  rw [names, resources]
  rfl

public theorem path (sk pk : Seed) :
    serverCertificatePath draws [root templates sk] [] (leaf templates sk pk)
      now (.dnsId Site.name) = ClientComp.pure (.ok [leaf templates sk pk,root templates sk]) := by
  have k : keyStrongEnough (leaf templates sk pk).tbsCertificate.subjectPublicKeyInfo = true :=
    strong _
  unfold serverCertificatePath
  rw [k, build_two]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [valid_two]
  rfl

open Spec.Tlsext Spec.Tlsext.Presentation

private theorem prefix_ok {der : Bytes} {c : Spec.X509.Certificate}
    (read : Spec.X509.decode der = some c) : certificateOf der = .ok c := by
  unfold Spec.X509.decode at read
  unfold certificateOf
  split at read
  · rename_i d h
    rw [h]
    exact congrArg Except.ok (Option.some.inj read)
  · contradiction

private theorem size24 {floor : Nat} (x : opaque<floor..2^24-1>) :
    Codec.encode x =
    Spec.Endian.beFixedBytes (lengthFieldWidth (2^24-1))
      ⟨x.items.length % UInt8.size ^ lengthFieldWidth (2^24-1),
        Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ++ x.items := by
  have e : x.items.flatMap Codec.encode = x.items := List.flatMap_singleton' _
  change x.encode = _
  unfold Vec.encode Vec.contents
  simp only [e]

private theorem entry_ok (sent : List ExtensionType) (der : Bytes)
    (len : der.length = 274) (c : Spec.X509.Certificate) (read : Spec.X509.decode der = some c) :
    certificateEntries sent 279 ([0,1,18] ++ der ++ [0,0]) = .ok [c] := by
  let v : opaque<0..2^24-1> := opaqueOf der (by rw [len]; decide)
  have hv : v.items = der := rfl
  have code : Codec.encode v = [0,1,18] ++ der := by
    rw [size24, hv, len]
    exact congrArg (· ++ der) (by decide +kernel)
  have got : decodeField opaque<0..2^24-1> ([0,1,18] ++ der ++ [0,0]) = .ok (v,[0,0]) := by
    rw [decodeField, (LawfulCodec.decode_eq_some_iff _ v [0,0]).mpr (by rw [code])]
    rfl
  rw [certificateEntries]
  · rw [got]
    have parsed : certificateOf v.items = .ok c := prefix_ok read
    let empty : opaque<0..2^16-1> := opaqueOf [] (by decide)
    have block : decodeField opaque<0..2^16-1> [0,0] = .ok (empty,[]) := by
      have encoding : Codec.encode empty ++ [] = [0,0] := by
        unfold empty
        decide +kernel
      rw [decodeField, (LawfulCodec.decode_eq_some_iff _ empty []).mpr encoding]
      rfl
    simp only [Except.bind, Bind.bind, parsed, block]
    rfl
  · simp

private theorem message_ok (sent : List ExtensionType) (der : Bytes)
    (len : der.length = 274) (c : Spec.X509.Certificate) (read : Spec.X509.decode der = some c) :
    readCertificateEntries sent (certMessage der len).body.items = .ok [c] := by
  let entry : Bytes := [0,1,18] ++ der ++ [0,0]
  have length : entry.length = 279 := by
    simp only [entry, List.length_append, List.length_cons, List.length_nil, len]
  let v : opaque<1..2^24-1> := opaqueOf entry (by rw [length]; decide)
  have hv : v.items = entry := rfl
  have code : Codec.encode v = [0,1,23] ++ entry := by
    rw [size24, hv, length]
    exact congrArg (· ++ entry) (by decide +kernel)
  have got : decodeWhole opaque<1..2^24-1> ([0,1,23] ++ entry) = .ok v := by
    rw [decodeWhole, (LawfulCodec.decodeExact_eq_some_iff _ v).mpr code]
    rfl
  change readCertificateEntries sent (0 :: ([0,1,23] ++ entry)) = _
  unfold readCertificateEntries
  change (decodeWhole opaque<1..2^24-1> ([0,1,23] ++ entry) >>= fun x =>
    certificateEntries sent x.items.length x.items) = _
  rw [got]
  change certificateEntries sent entry.length entry = _
  rw [length]
  exact entry_ok sent der len c read

private theorem lift_bind {α β : Type} (a : α) (f : α → ClientComp β) :
    ((liftM (m := Except AlertDescription) (.ok a) : ClientComp α) >>= f) = f a := rfl

private theorem accept_parsed (cfg : Config) (s : Session) (m : Handshake)
    (sk pk : Seed)
    (anchors : cfg.anchors.filterMap Spec.X509.decode = [root templates sk])
    (target : cfg.host = Site.name)
    (parsed : readCertificateEntries (sentExtensionTypes s.offer) m.body.items =
      .ok [leaf templates sk pk]) :
    verifyServerCertificate cfg epoch s m = ClientComp.pure (s.record m, .ed25519 pk) := by
  unfold verifyServerCertificate
  rw [anchors, parsed, lift_bind]
  simp only [target, path, service_key]
  rfl

private theorem anchor_parsed (der : Bytes) (c : Spec.X509.Certificate)
    (h : Spec.X509.decode der = some c) :
    (config der).anchors.filterMap Spec.X509.decode = [c] := by
  simp only [config, h, Option.isSome_some, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]

public theorem check_message (sk pk : Seed) (s : Session) :
    let m := (certMessage (leaf templates sk pk).encode (leaf_width sk pk)).toHandshake
    verifyServerCertificate (config (root templates sk).encode) epoch s m =
      ClientComp.pure (s.record m, .ed25519 pk) := by
  have rootDec := decode_root templates sk ((checks id).rootFormat sk)
  have leafDec := decode_leaf templates sk pk (leaf_format sk pk)
  exact accept_parsed _ _ _ sk pk (anchor_parsed _ _ rootDec) rfl
    (message_ok _ _ (leaf_width sk pk) _ leafDec)

/-- For any issuer selection, including the fallback on a key collision,
the concrete certificate message yields the service public key and advances
the transcript, without requiring a successful connection as a hypothesis. -/
public theorem certificate_accepts (derive : Derive) (seed : Bytes) (hs : seed.length = 64)
    (s : Session) :
    let p := profile (issuer derive) seed
    let m := (certMessage (chain (issuer derive) seed).leaf
      ((widths derive).lengths seed hs).2).toHandshake
    verifyServerCertificate p.cfg epoch s m = ClientComp.pure (s.record m, key seed) := by
  let sk := half seed 0
  let pk := Spec.Ed25519.publicKey (half seed 32)
  have both : ∃ k, chain (issuer derive) seed =
      ⟨(root templates k).encode,(leaf templates k pk).encode⟩ := by
    unfold chain issuer Direct.issuedSite selectIssuer selectCandidate
    split
    · exact ⟨derive sk,rfl⟩
    · exact ⟨sk,rfl⟩
  obtain ⟨k, hk⟩ := both
  have reduce (c : Certificates) (hc : c.leaf.length = 274)
      (eq : c = ⟨(root templates k).encode,(leaf templates k pk).encode⟩) :
      let m := (certMessage c.leaf hc).toHandshake
      verifyServerCertificate (config c.root) epoch s m =
        ClientComp.pure (s.record m, key seed) := by
    subst c
    exact check_message k pk s
  exact reduce _ _ hk

end TlsAuthentication.Witness.Site.Example
