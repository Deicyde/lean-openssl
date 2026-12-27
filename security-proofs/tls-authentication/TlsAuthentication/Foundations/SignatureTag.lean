module

public import TlsAuthentication.Foundations.Signatures
public import TlsAuthentication.Targets.Client
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Signature
import all TlsAuthentication.Transcript
import all tls.Config
import all tls.ClientComp
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.HelloChecks
import all tls.Messages.ClientHello
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Recovering the game tag for the checked CertificateVerify

The low-level verifier accepts a wider range of algorithms than the client
offers. Recover the offered list from the effective ClientHello, including
the retry path, and use the handshake-specific legality check.
-/
namespace TlsAuthentication.Foundations.Signatures
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

/-- Invert the six signing tags, with the no-op tag for all other algorithms. -/
@[expose] public def tag (alg : SignatureScheme) : Nat :=
  if alg = SignatureScheme.ecdsa_secp256r1_sha256 then 0 else
  if alg = SignatureScheme.ecdsa_secp384r1_sha384 then 1 else
  if alg = SignatureScheme.rsa_pss_rsae_sha256 then 2 else
  if alg = SignatureScheme.rsa_pss_rsae_sha384 then 3 else
  if alg = SignatureScheme.rsa_pss_rsae_sha512 then 4 else
  if alg = SignatureScheme.ed25519 then 5 else 7

public theorem tag_correct {alg : SignatureScheme} (supported : alg ∈ supportedSignatureAlgorithms)
    (legal : schemeIsLegalInCertificateVerify alg = true) : scheme (tag alg) = some alg := by
  simp only [supportedSignatureAlgorithms, List.mem_cons, List.not_mem_nil, or_false] at supported
  rcases supported with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | decide +kernel | simp [schemeIsLegalInCertificateVerify] at legal

public theorem parsed_unique {msg : Handshake} {a b : CertificateVerify}
    (pa : ParsedSignature msg a) (pb : ParsedSignature msg b) : a = b := by
  obtain ⟨ra, da, sa⟩ := pa
  obtain ⟨rb, db, sb⟩ := pb
  obtain ⟨eq, rfl⟩ := Prod.mk.inj (Except.ok.inj (da.symm.trans db))
  have eqs := Except.ok.inj (sa.symm.trans sb)
  cases a
  cases b
  cases eq
  cases eqs
  rfl

private theorem ext_eq {t : ExtensionType} {bs : Bytes} {e : Extension}
    (ok : extension t bs = some e) : e.extension_type = t ∧ e.extension_data.items = bs := by
  obtain ⟨v, made, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,Framing.items_of made⟩

local instance : LawfulCodec SignatureSchemeList :=
  LawfulCodec.ofFields (β := SignatureSchemeList) (·.supported_signature_algorithms) (⟨·⟩)
    (fun _ => rfl) (fun _ => rfl)

private theorem schemes_recovered {ch : ClientHello} {e : SignatureSchemeList}
    (h : extensionData ch.extensionList ExtensionType.signature_algorithms = some (Codec.encode e)) :
    offeredSignatureAlgorithms ch = e.supported_signature_algorithms.items := by
  rw [offeredSignatureAlgorithms, h]
  simp only [Option.bind_some, (LawfulCodec.decodeExact_eq_some_iff _ e).mpr rfl,
    Option.map_some,Option.getD_some]

private theorem offer_decoded {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {extra : Option Bytes} {ch : ClientHello} {bs : Bytes}
    (h : makeOffer cfg random sid shares extra = some (ch,bs)) :
    offeredSignatureAlgorithms ch = cfg.signatureAlgorithms := by
  unfold makeOffer at h
  obtain ⟨groups,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨schemes,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨versions,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entries,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨host,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨names,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases extra
  all_goals
    obtain ⟨cookie,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tls12,h12,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g,eg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,es,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨session,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨suites,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨compression,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ext,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bytes,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have skip (x : Extension) (xs : List Extension)
        (hx : x.extension_type ≠ ExtensionType.signature_algorithms) :
        extensionData (x :: xs) ExtensionType.signature_algorithms = extensionData xs ExtensionType.signature_algorithms := by
      simp [extensionData, List.find?, beq_eq_false_iff_ne.mpr hx]
    have old (xs : List Extension) :
        extensionData (tls12 ++ xs) ExtensionType.signature_algorithms = extensionData xs ExtensionType.signature_algorithms := by
      have eq := congrArg (fun o : Option (List Extension) => o.getD []) h12
      change _ = tls12 at eq
      rw [← eq]
      rfl
    have hit (xs : List Extension) :
        extensionData (s :: xs) ExtensionType.signature_algorithms = some s.extension_data.items := by
      simp [extensionData,List.find?,(ext_eq es).1]
    refine Eq.trans (schemes_recovered (e := ⟨schemes⟩) ?_) (Framing.items_of hs)
    simp only [ClientHello.extensionList, Option.map_some, Option.getD_some, Framing.items_of he,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [skip g _ (by rw [(ext_eq eg).1]; decide +kernel), old, hit, (ext_eq es).2]

private theorem first_offer {cfg : Config} {xs ys : Trace} {hello : Hello} {bs : Bytes}
    (h : Runs (buildClientHello cfg) xs (hello, bs) ys) :
    offeredSignatureAlgorithms hello.offer = cfg.signatureAlgorithms := by
  unfold buildClientHello at h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨⟨offer, bytes⟩, _, ok, last⟩ := Runs.bind_iff.mp h
  obtain ⟨equal, _⟩ := Runs.pure_iff.mp last
  cases equal
  exact offer_decoded (Framing.succeeds ok)

private theorem second_offer {cfg : Config} {xs ys : Trace} {first hello : Hello}
    {retry : ServerHello} {bs : Bytes}
    (h : Runs (buildClientHello2 cfg first retry) xs (hello, bs) ys) :
    offeredSignatureAlgorithms hello.offer = cfg.signatureAlgorithms := by
  unfold buildClientHello2 at h
  dsimp only at h
  split at h
  case' h_2 =>
    obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  all_goals
    obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    obtain ⟨⟨offer, bytes⟩, _, ok, last⟩ := Runs.bind_iff.mp h
    obtain ⟨equal, _⟩ := Runs.pure_iff.mp last
    cases equal
    exact offer_decoded (Framing.succeeds ok)

private theorem initial_offer {hello : Hello} {msg : Incoming} {xs ys : Trace} {s : Session}
    (ok : Runs (readServerHello hello msg) xs s ys) :
    s.offer = hello.offer := by
  unfold readServerHello at ok
  obtain ⟨_, _, hf, h⟩ := Runs.bind_iff.mp ok
  obtain ⟨_, rfl⟩ := Runs.lift_iff.mp hf
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    cases h
  split at h
  case' h_2 =>
    obtain ⟨_, _, hshare, _⟩ := Runs.bind_iff.mp h
    cases hshare
  obtain ⟨_, _, hshare, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, rfl⟩ := Runs.pure_iff.mp hshare
  obtain ⟨⟨_, _⟩, _, hneg, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, rfl⟩ := Runs.lift_iff.mp hneg
  split at h
  · obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp h
    rfl
  · cases h

private theorem negotiated_offer {cfg : Config} {b : Wire} {t xs : Trace} {before : Session}
    (h : b.Negotiated cfg t before xs) :
    offeredSignatureAlgorithms before.offer = cfg.signatureAlgorithms := by
  obtain ⟨hello, initial, hellos, accepted, _, req⟩ := h
  have same : before.offer = hello.offer := by
    refine Eq.trans ?_ (initial_offer accepted)
    split at req
    · rw [req]; rfl
    · obtain ⟨_, rfl⟩ := request_recorded req
      rfl
  rw [same]
  obtain ⟨first, tail, made, retry⟩ := hellos
  split at retry
  · rw [retry.2.2]
    exact first_offer made
  · obtain ⟨_, _, _, _, twice⟩ := retry
    exact second_offer twice

/-- A parsed signature on a captured flight has a valid signing-game tag. -/
public theorem captured_tag {r : Recorder} {addr : Vector UInt8 4} {x : Sample}
    {v : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    {cv : CertificateVerify} (cap : Captured r addr x v last t b w)
    (parsed : ParsedSignature w.signature.toHandshake cv) :
    scheme (tag cv.algorithm) = some cv.algorithm := by
  obtain ⟨_, _, _, _, _, _, checked, evidence⟩ := cap
  obtain ⟨cv', orig, legal, offered, _⟩ := accepts_of_evidence evidence
  obtain rfl := parsed_unique parsed orig
  refine tag_correct (x.config.signatureAlgorithms_supported.2 ?_) legal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, negotiated⟩, _⟩ := checked
  rw [← negotiated_offer negotiated]
  exact List.contains_iff_mem.mp offered

end TlsAuthentication.Foundations.Signatures
