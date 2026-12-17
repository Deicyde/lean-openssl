module

public import TlsAuthentication.Witness.Example
import all tls.Wire.Presentation
import all tls.Wire
import all tls.Messages.HelloChecks
import all tls.ClientComp

/-!
# A direct public front end for the one-slot example

The selector consumes one clear ClientHello record, checks the SNI and
selected algorithms and looks up the public leaf. The formatter echoes the
session identifier and writes the share and random supplied by the responder.
-/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext

@[expose] public def extMessage : Incoming :=
  ⟨⟨HandshakeType.encrypted_extensions, opaqueOf [0,0] (by decide)⟩,true⟩

/-- Empty request context, one 274-byte DER certificate, no entry extensions. -/
@[expose] public def certMessage (der : Bytes) (h : der.length = 274) : Incoming :=
  ⟨⟨HandshakeType.certificate, opaqueOf ([0,0,1,23,0,1,18] ++ der ++ [0,0]) (by
    simp only [List.length_append, List.length_cons, List.length_nil,h]; decide)⟩,true⟩

@[expose] public def offeredName (ch : ClientHello) : Option Bytes := do
  let [e] := ch.extensionList.filter (fun x => x.extension_type == ExtensionType.server_name)
    | none
  let names ← Codec.decodeExact (α := ServerNameList) e.extension_data.items
  let [s] := names.server_name_list.items | none
  if s.name_type = NameType.host_name then some s.name.items else none

@[expose] public def selectOffer (p : PublicInput) (slot : Service.Slot) : Option Service.Draft := do
  if slot.retry.isSome then return ← none
  let raw := slot.pending.drop 5
  let m ← Codec.decodeExact (α := Handshake) raw
  let ch ← clientHelloMessage (Wire.bytes m)
  let g ← p.directory.head?
  let der ← p.publicCertificates[g.certificateIndex]?
  if h : der.length = 274 then
    if slot.pending = plain ContentType.handshake 0x0301 (Wire.bytes m) ∧
        (Wire.bytes m).length = 186 ∧ m.msg_type = HandshakeType.client_hello ∧
        ch.encode = m.body.items ∧ ch.legacy_session_id.items.length = 32 ∧
        offeredName ch = some g.name ∧ NamedGroup.x25519 ∈ offeredGroups ch ∧
        SignatureScheme.ed25519 ∈ offeredSignatureAlgorithms ch ∧
        CipherSuite.TLS_AES_128_GCM_SHA256 ∈ ch.cipher_suites.items ∧
        ExtensionType.supported_versions ∈ sentExtensionTypes ch ∧
        ExtensionType.key_share ∈ sentExtensionTypes ch ∧
        ((offeredShares ch).find? (fun k => k.group == NamedGroup.x25519)).isSome then
      return ⟨m, NamedGroup.x25519, g.name, g.key, SignatureScheme.ed25519,
        extMessage, none, certMessage der h⟩
    else none
  else none

/-- ServerHello selects TLS 1.3, AES-128-GCM-SHA256 and X25519. -/
@[expose] public def helloBody (random sid share : Bytes) : Bytes :=
  [3,3] ++ random ++ [32] ++ sid ++ [0x13,1,0,0,46,0,43,0,2,3,4,0,51,0,36,0,29,0,32] ++ share

@[expose] public def formatHello (_ : Service.Slot) (d : Service.Draft) (random share : Bytes) :
    Incoming :=
  let sid := ((clientHelloMessage (Wire.bytes d.offer)).map
    (fun ch => ch.legacy_session_id.items)).getD []
  let bs := helloBody random sid share
  if h : bs.length = 118 then
    ⟨⟨HandshakeType.server_hello, opaqueOf bs (by rw [h]; decide)⟩,true⟩
  else ⟨⟨HandshakeType.server_hello, opaqueOf [] (by decide)⟩,true⟩

@[expose] public def front : Direct.Front := ⟨selectOffer, formatHello⟩

end TlsAuthentication.Witness.Site.Example
