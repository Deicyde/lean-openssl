module

public import TlsAuthentication.Witness.ClientRecords
public import TlsAuthentication.Witness.ClientRun
import all TlsAuthentication.Witness.ClientPath
import all TlsAuthentication.Witness.Example
import all TlsAuthentication.Witness.PublicFrontProof
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Events
import all tls.Messages.HelloChecks
import all X509
import all Endian

/-!
# The five reported messages of a direct flight

The event parser reads the same issued leaf as the certificate verifier.
In particular its more permissive entry traversal stops after one entry.
-/

namespace TlsAuthentication.Witness.Site.Driver
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation

private theorem leaf_bytes (derive : Issuance.Derive) (seed : Bytes) :
    ∃ c, Spec.X509.decode (chain (Example.issuer derive) seed).leaf = some c ∧
      c.encode = (chain (Example.issuer derive) seed).leaf := by
  let pk := Spec.Ed25519.publicKey (half seed 32)
  have ok (sk : Issuance.Seed) :
      ∃ c, Spec.X509.decode (Issuance.leaf Example.templates sk pk).encode = some c ∧
        c.encode = (Issuance.leaf Example.templates sk pk).encode :=
    ⟨_, Issuance.decode_leaf _ sk pk (Example.leaf_format sk pk), rfl⟩
  unfold chain Example.issuer Direct.issuedSite selectIssuer selectCandidate
  split
  · exact ok (derive (half seed 0))
  · exact ok (half seed 0)

private theorem one_entry (der : Bytes) (len : der.length = 274) (c : Spec.X509.Certificate)
    (read : Spec.X509.decode der = some c) :
    entryCertificates 279 ([0,1,18] ++ der ++ [0,0]) = [c] := by
  let v : opaque<0..2^24-1> := opaqueOf der (by rw [len]; decide)
  have hv : v.items = der := rfl
  have code : Codec.encode v = [0,1,18] ++ der := by
    rw [Example.size24, hv, len]
    exact congrArg (· ++ der) (by decide +kernel)
  let empty : opaque<0..2^16-1> := opaqueOf [] (by decide)
  have encoding : Codec.encode empty ++ [] = [0,0] := by unfold empty; decide +kernel
  have parsed : decode (α := opaque<0..2^24-1>) ([0,1,18] ++ der ++ [0,0]) = some (v,[0,0]) :=
    (LawfulCodec.decode_eq_some_iff _ v [0,0]).mpr (by rw [code])
  rw [entryCertificates, parsed]
  dsimp only
  rw [hv,read]
  dsimp only
  rw [(LawfulCodec.decode_eq_some_iff _ empty []).mpr encoding]
  change c :: entryCertificates 278 [] = [c]
  rw [entryCertificates]
  rw [show decode (α := opaque<0..2^24-1>) [] = none by decide +kernel]
  rfl

private theorem cert_event (der : Bytes) (len : der.length = 274) (c : Spec.X509.Certificate)
    (read : Spec.X509.decode der = some c) :
    parseServerMessage (Example.certMessage der len).toHandshake = .certificate [c] := by
  let entry : Bytes := [0,1,18] ++ der ++ [0,0]
  have length : entry.length = 279 := by
    simp only [entry, List.length_append, List.length_cons, List.length_nil, len]
  let v : opaque<1..2^24-1> := opaqueOf entry (by rw [length]; decide)
  have hv : v.items = entry := rfl
  have code : Codec.encode v = [0,1,23] ++ entry := by
    rw [Example.size24, hv, length]
    exact congrArg (· ++ entry) (by decide +kernel)
  change ((Codec.decodeExact (α := opaque<1..2^24-1>) ([0,1,23] ++ entry)).map fun v =>
      ServerMessage.certificate (entryCertificates v.items.length v.items)).getD
        (.other HandshakeType.certificate) = _
  rw [(LawfulCodec.decodeExact_eq_some_iff _ v).mpr code, Option.map_some]
  rw [hv,length,show entryCertificates 279 entry = [c] from one_entry _ len _ read]
  rfl

private theorem hello_event {m : Spec.Tlsext.Handshake} {sh : ServerHello}
    (read : serverHelloOf (Wire.bytes m) = some sh) :
    parseServerMessage m = .serverHello sh := by
  unfold serverHelloOf at read
  rw [(LawfulCodec.decodeExact_eq_some_iff _ m).mpr (Direct.encoded m)] at read
  simp only [Option.bind_some] at read
  split at read
  · rename_i tag
    simp only [parseServerMessage,tag,↓reduceIte,read]
    rfl
  · contradiction

private theorem signature_event (cv : CertificateVerify) :
    parseServerMessage (Direct.cvMessage cv).toHandshake = .certificateVerify cv.algorithm := by
  change ((decode (α := SignatureScheme) (Codec.encode cv.algorithm ++ Codec.encode cv.signature)).map
    (ServerMessage.certificateVerify ·.1)).getD (.other HandshakeType.certificate_verify) = _
  rw [(LawfulCodec.decode_eq_some_iff _ cv.algorithm (Codec.encode cv.signature)).mpr rfl]
  rfl

/-- Exact event order, reporting all and only the single issued leaf. -/
public theorem event_messages {derive : Issuance.Derive} {seed : Bytes}
    {slot : Service.Slot} {d : Service.Draft} {offer : ClientHello} {peer : KeyShareEntry}
    {random share : Bytes} {hello : Incoming} {cv : CertificateVerify}
    (hs : seed.length = 64)
    (parsed : Example.Parsed (profile (Example.issuer derive) seed) slot d offer peer)
    (neg : Service.Negotiated slot offer d.group random share hello Direct.suite)
    (alg : cv.algorithm = SignatureScheme.ed25519) (before : Session) :
    Handshake.Messages (chain (Example.issuer derive) seed).leaf
      ([hello, d.extensions, d.certificate, Direct.cvMessage cv, Direct.finishMessage before].map
        (fun m => Event.serverMessage (parseServerMessage m.toHandshake))) := by
  obtain ⟨_,_,sh,_,read,_⟩ := neg
  obtain ⟨c,decoded,bytes⟩ := leaf_bytes derive seed
  obtain ⟨g,mem,der,len,loc,_,_,cert⟩ := parsed.leaf
  have eq : g = grant seed := List.mem_singleton.mp mem
  subst g
  change some (chain (Example.issuer derive) seed).leaf = some der at loc
  cases loc
  have width := ((Example.widths derive).lengths seed hs).2
  refine ⟨sh,c,?_,bytes⟩
  simp only [List.map_cons,List.map_nil,hello_event read,parsed.ext,cert,
    cert_event _ width c decoded,signature_event,alg]
  rfl

end TlsAuthentication.Witness.Site.Driver
