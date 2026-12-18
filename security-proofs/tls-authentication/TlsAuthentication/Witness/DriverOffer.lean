module

public import TlsAuthentication.Witness.ClientReply
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Witness.ClientOffer
import all TlsAuthentication.Witness.ClientHelloRead
import all TlsAuthentication.Witness.Flight
import all tls.Messages.ClientHello
import all tls.Messages.HelloChecks
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.ClientComp
import all tls.Records.Output
import all Endian
import all Notation

/-!
# Executing the initial offer and selecting the service

The three byte vectors returned by the two public draws and one private
draw are arbitrary. Only their lengths enter the serialization proof.
-/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

namespace Builder
private abbrev V := Vector UInt8 32

private theorem vec_ok {α : Type} [Codec α] {lo hi : Nat} (v : Vec α lo hi) :
    vectorOf? v.items = some v := by
  rw [vectorOf?,dite_eq_left ⟨v.floor_le,v.le_ceiling⟩]

private def entry (p : V) : KeyShareEntry :=
  ⟨NamedGroup.x25519, opaqueOf p.toList (by rw [Vector.length_toList]; decide)⟩

private theorem entry_ok (p : V) :
    vectorOf? p.toList = some (entry p).key_exchange := vec_ok (entry p).key_exchange

private theorem entry_len (p : V) :
    ([entry p].flatMap Codec.encode).length = 36 := by
  rw [List.flatMap_cons, List.flatMap_nil,List.append_nil]
  exact Framing.entry_len (group := NamedGroup.x25519) (entry_ok p)

private def entries (p : V) : KeyShareClientHello :=
  ⟨⟨[entry p],Nat.zero_le _,by rw [entry_len]; decide⟩⟩

private theorem entries_len (p : V) : (Codec.encode (entries p)).length = 38 := by
  change (Codec.encode (entries p).client_shares).length = _
  rw [Framing.vec_len,show (entries p).client_shares.items = [entry p] from rfl,entry_len]
  decide +kernel

private def share (p : V) : Extension :=
  ⟨ExtensionType.key_share,opaqueOf (Codec.encode (entries p))
    (by rw [entries_len]; decide)⟩

private theorem share_ok (p : V) :
    extension ExtensionType.key_share (Codec.encode (entries p)) = some (share p) := by
  unfold extension
  rw [show vectorOf? (Codec.encode (entries p)) = some (share p).extension_data from vec_ok (share p).extension_data]
  rfl

private def fixedExts : List Extension :=
  [⟨ExtensionType.supported_groups, opaqueOf [0,2,0,29] (by decide)⟩,
   ⟨ExtensionType.session_ticket,opaqueOf [] (by decide)⟩,
   ⟨ExtensionType.encrypt_then_mac,opaqueOf [] (by decide)⟩,
   ⟨ExtensionType.extended_master_secret,opaqueOf [] (by decide)⟩,
   ⟨ExtensionType.signature_algorithms,opaqueOf [0,2,8,7] (by decide)⟩,
   ⟨ExtensionType.supported_versions,opaqueOf [2,3,4] (by decide)⟩,
   ⟨ExtensionType.psk_key_exchange_modes,opaqueOf [1,1] (by decide)⟩]

private def names : ServerNameList :=
  ⟨⟨[⟨NameType.host_name,opaqueOf Site.name (by decide +kernel)⟩],
     by decide +kernel,by decide +kernel⟩⟩

private def sni : Extension :=
  ⟨ExtensionType.server_name,opaqueOf ([0,14,0,0,11] ++ Site.name) (by decide +kernel)⟩

private theorem exts_len (p : V) :
    ((fixedExts ++ [share p,sni]).flatMap Codec.encode).length = 103 := by
  rw [List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append,
    Framing.ext_len (share_ok p),entries_len]
  decide +kernel

private def exts (p : V) : Vec Extension 0 (2^16-1) :=
  ⟨fixedExts ++ [share p,sni],Nat.zero_le _,by rw [exts_len]; decide⟩

private def session (sid : V) : Vec UInt8 0 32 :=
  opaqueOf sid.toList (by rw [Vector.length_toList]; decide)

private def offer (r sid p : V) : ClientHello :=
  ⟨ProtocolVersion.tls1_2,r,session sid,⟨cipherSuites,by decide +kernel,by decide +kernel⟩,
    opaqueOf [0] (by decide),some (exts p)⟩

private theorem body_len (r sid p : V) : (offer r sid p).encode.length = 182 := by
  have h := Framing.payload_len (offer r sid p) (exts p) rfl
  rw [h, Framing.vec_len, Framing.vec_len, Framing.vec_len, Framing.vec_len,
    show (exts p).items = fixedExts ++ [share p,sni] from rfl,exts_len,
    show (offer r sid p).legacy_session_id.items = sid.toList from rfl, Framing.uint8s,
    Vector.length_toList,show (offer r sid p).cipher_suites.items = cipherSuites from rfl,
    show (offer r sid p).legacy_compression_methods.items = [0] from rfl]
  decide +kernel

private def msg (r sid p : V) : Handshake :=
  ⟨HandshakeType.client_hello,opaqueOf (offer r sid p).encode (by rw [body_len]; decide)⟩

private theorem make_msg (r sid p : V) :
    handshake? HandshakeType.client_hello (offer r sid p).encode = some (Codec.encode (msg r sid p)) := by
  unfold handshake?
  rw [show vectorOf? (offer r sid p).encode = some (msg r sid p).body from vec_ok (msg r sid p).body]
  rfl

private def groups : NamedGroupList :=
  ⟨⟨[NamedGroup.x25519], by decide +kernel, by decide +kernel⟩⟩
private def schemes : SignatureSchemeList :=
  ⟨⟨[SignatureScheme.ed25519], by decide +kernel, by decide +kernel⟩⟩
private def versions : SupportedVersions :=
  ⟨⟨[ProtocolVersion.tls1_3], by decide +kernel, by decide +kernel⟩⟩

private theorem group_ok :
    extension ExtensionType.supported_groups (Codec.encode groups) =
      some ⟨ExtensionType.supported_groups,opaqueOf [0,2,0,29] (by decide)⟩ := by decide +kernel
private theorem scheme_ok :
    extension ExtensionType.signature_algorithms (Codec.encode schemes) =
      some ⟨ExtensionType.signature_algorithms,opaqueOf [0,2,8,7] (by decide)⟩ := by decide +kernel
private theorem version_ok :
    extension ExtensionType.supported_versions (Codec.encode versions) =
      some ⟨ExtensionType.supported_versions,opaqueOf [2,3,4] (by decide)⟩ := by decide +kernel
private theorem name_ok : extension ExtensionType.server_name (Codec.encode names) = some sni := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1700000 in
private theorem make_ok (root : Bytes) (r sid p : V) :
    makeOffer (config root) r sid.toList [entry p] none =
      some (offer r sid p,Codec.encode (msg r sid p)) := by
  unfold makeOffer
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok groups.named_group_list,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok schemes.supported_signature_algorithms,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok versions.versions,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok (entries p).client_shares,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok names.server_name_list,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,group_ok,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,scheme_ok,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,version_ok,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,share_ok p,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,name_ok,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok (session sid),?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok (offer r sid p).cipher_suites,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,vec_ok (exts p),?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,make_msg r sid p,rfl⟩

private theorem int_ok {α : Type} {v : Option α} {a : α} (ok : v = some a) :
    Runs (orInternal v) [] a [] := by rw [ok]; exact .done

private theorem entry_built (a : V) :
    Runs (keyShare NamedGroup.x25519) [.action (.draw .privateDrbg 32) a.toList]
      (entry (Spec.X25519.publicKey a),.x25519 a) [] := by
  unfold keyShare
  simp only [show (NamedGroup.x25519 == NamedGroup.X25519MLKEM768) = false by decide +kernel,
    Bool.false_eq_true,beq_self_eq_true,↓reduceIte]
  refine Runs.bind_iff.mpr ⟨_,[],Runs.perform_iff.mpr rfl,?_⟩
  refine Runs.bind_iff.mpr ⟨_,[],int_ok (vector32 a),?_⟩
  refine Runs.bind_iff.mpr ⟨_,[],int_ok (entry_ok _),?_⟩
  exact .done

private def client (r sid a : V) : Hello :=
  ⟨offer r sid (Spec.X25519.publicKey a),none,[(entry (Spec.X25519.publicKey a),.x25519 a)]⟩

private theorem built (root : Bytes) (r sid a : V) :
    Runs (buildClientHello (config root))
      [.action (.draw .publicDrbg 32) r.toList,.action (.draw .publicDrbg 32) sid.toList,
       .action (.draw .privateDrbg 32) a.toList]
      (client r sid a,Codec.encode (msg r sid (Spec.X25519.publicKey a))) [] := by
  unfold buildClientHello
  refine Runs.bind_iff.mpr ⟨_,_,Runs.perform_iff.mpr rfl,?_⟩
  refine Runs.bind_iff.mpr ⟨_,_,Runs.perform_iff.mpr rfl,?_⟩
  refine Runs.bind_iff.mpr ⟨[(entry (Spec.X25519.publicKey a),.x25519 a)],[],?_,?_⟩
  · exact Runs.bind_iff.mpr ⟨_,[],entry_built a,.done⟩
  refine Runs.bind_iff.mpr ⟨_,[],int_ok (vector32 r),?_⟩
  refine Runs.bind_iff.mpr ⟨_,[],int_ok (make_ok root r sid _),?_⟩
  exact .done

private theorem msg_size (r sid p : V) : (Codec.encode (msg r sid p)).length = 186 := by
  rw [Framing.hs_len (make_msg r sid p),body_len]

private theorem group_member (r sid p : V) :
    NamedGroup.x25519 ∈ offeredGroups (offer r sid p) := by
  change NamedGroup.x25519 ∈ ((Codec.decodeExact (α := NamedGroupList) [0,2,0,29]).map
    (·.named_group_list.items)).getD []
  decide +kernel

private theorem scheme_member (r sid p : V) :
    SignatureScheme.ed25519 ∈ offeredSignatureAlgorithms (offer r sid p) := by
  change SignatureScheme.ed25519 ∈ ((Codec.decodeExact (α := SignatureSchemeList) [0,2,8,7]).map
    (·.supported_signature_algorithms.items)).getD []
  decide +kernel

private theorem named (r sid p : V) :
    offeredName (offer r sid p) = some Site.name := by
  have filter : (offer r sid p).extensionList.filter
        (fun x => x.extension_type == ExtensionType.server_name) = [sni] := by rfl
  unfold offeredName
  rw [filter]
  decide +kernel

private theorem sent (r sid p : V) :
    sentExtensionTypes (offer r sid p) = [10,35,22,23,13,43,45,51,0] := by rfl

private def request (bs : Bytes) : Service.Slot :=
  { pending := Framing.handshakeRecord 0x0301 bs }

attribute [local irreducible] key secret credential chain

private theorem selected (derive : Issuance.Derive) (seed : Bytes) (hs : seed.length = 64)
    (r sid p : V) :
    ∃ d, front.select (profile (issuer derive) seed) (request (Codec.encode (msg r sid p))) = some d ∧
      d.offer = msg r sid p := by
  let m := msg r sid p
  let ch := offer r sid p
  let leaf := (chain (issuer derive) seed).leaf
  let slot := request (Codec.encode m)
  have hx : leaf.length = 274 := ((widths derive).lengths seed hs).2
  have len : (Wire.bytes m).length = 186 := (Direct.encoded m) ▸ msg_size r sid p
  have frame : slot.pending = Targets.plain ContentType.handshake 0x0301 (Wire.bytes m) := by
    change Framing.handshakeRecord 0x0301 (Codec.encode m) = _
    rw [Direct.encoded,Framing.handshakeRecord_eq _ _ (by omega)]
  have dec : Codec.decodeExact (slot.pending.drop 5) = some m := by
    exact (LawfulCodec.decodeExact_eq_some_iff _ m).mpr rfl
  have read : clientHelloMessage (Wire.bytes m) = some ch := by
    rw [← Direct.encoded]
    exact (offer_decoded (make_ok [] r sid p)).1
  have shares : offeredShares ch = [entry p] := (offer_decoded (make_ok [] r sid p)).2
  have he : (ch.legacy_session_id.items).length = 32 := Vector.length_toList
  have hc : CipherSuite.TLS_AES_128_GCM_SHA256 ∈ ch.cipher_suites.items := by
    change CipherSuite.TLS_AES_128_GCM_SHA256 ∈ cipherSuites
    decide +kernel
  have hv : ExtensionType.supported_versions ∈ sentExtensionTypes ch := by
    rw [sent]; decide +kernel
  have hk : ExtensionType.key_share ∈ sentExtensionTypes ch := by
    rw [sent]; decide +kernel
  have hit : ((offeredShares ch).find? (fun k => k.group == NamedGroup.x25519)).isSome = true := by
    rw [shares]; rfl
  refine ⟨⟨m,NamedGroup.x25519,Site.name,key seed,SignatureScheme.ed25519,extMessage,
    none,certMessage leaf hx⟩,?_,rfl⟩
  change selectOffer (profile (issuer derive) seed) slot = _
  simp only [selectOffer, show slot.retry = none from rfl, Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff]
  refine ⟨m,dec,ch,read,grant seed,rfl,leaf,rfl,?_⟩
  rw [dite_eq_left hx, ite_eq_left ⟨frame,len,rfl,rfl,he,named r sid p,group_member r sid p,
    scheme_member r sid p,hc,hv,hk,hit⟩]
  rfl

end Builder
attribute [local irreducible] law credential secret key chain Channel.serverExchange

/-- The three draws always produce the advertised single-record ClientHello.
The public selector recognizes this record for every enrollment seed and
selects its only X25519 public share. -/
public theorem offer_selected (derive : Issuance.Derive) (seed : Bytes) (hs : seed.length = 64)
    (r sid a : Vector UInt8 32) :
    ∃ client bs d,
      Runs (buildClientHello (profile (issuer derive) seed).cfg)
        [.action (.draw .publicDrbg 32) r.toList,.action (.draw .publicDrbg 32) sid.toList,
         .action (.draw .privateDrbg 32) a.toList] (client,bs) [] ∧
      bs.length = 186 ∧
      let slot : Service.Slot := {pending := Framing.handshakeRecord 0x0301 bs}
      front.select (profile (issuer derive) seed) slot = some d ∧
      bs = Codec.encode d.offer ∧
      ∀ offer peer, Service.Selected slot d offer peer →
        peer.key_exchange.items = (Spec.X25519.publicKey a).toList := by
  let p := Spec.X25519.publicKey a
  obtain ⟨d,sel,eq⟩ := Builder.selected derive seed hs r sid p
  have built := Builder.built (chain (issuer derive) seed).root r sid a
  refine ⟨_,_,d,built,Builder.msg_size r sid p,sel,congrArg Codec.encode eq.symm,?_⟩
  intro offer peer parsed
  rw [← eq] at built
  obtain ⟨_,_,x,hk,hp⟩ := build_binding built parsed
  have h : [(Builder.entry p,PrivateKey.x25519 a)] = [(peer,.x25519 x)] := hk
  cases h
  exact hp

private theorem server_key (a b : Vector UInt8 32)
    (nz : Spec.X25519.isAllZero (Spec.X25519.sharedSecret b (Spec.X25519.publicKey a)) = false) :
    Channel.serverExchange NamedGroup.x25519 (Spec.X25519.publicKey a).toList b.toList ≠ none := by
  rw [Channel.serverExchange,ite_eq_left rfl]
  simp only [fixed32,Option.bind_eq_bind,Option.bind_some,nz,Bool.false_eq_true,↓reduceIte]
  exact Option.some_ne_none _

private theorem receive_selected (derive : Issuance.Derive) (ω : Tape) {bs : Bytes} {d : Service.Draft}
    (sel : front.select (profile (issuer derive) ω.1.1)
      {pending := Framing.handshakeRecord 0x0301 bs} = some d) :
    let packet := Framing.handshakeRecord 0x0301 bs
    let slot : Service.Slot := {pending := packet}
    ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0 packet).2 =
      (Direct.responder front).respond (secret ω.1.1) (initial ω.1).coins.val slot d := by
  let s := initial ω.1
  let slot : Service.Slot := {pending := Framing.handshakeRecord 0x0301 bs}
  change (Site.receive _ _ _ _ _).2 = _
  rw [Site.receive,ite_eq_left ⟨rfl,rfl⟩]
  change (match front.select (profile (issuer derive) ω.1.1) slot with
    | none => ({s with slot}, ([] : Bytes), ([] : History))
    | some draft => ({s with slot := {consumed := true}},
      (Direct.responder front).respond (secret ω.1.1) s.coins.val slot draft)).2 = _
  rw [sel]

/-- A non-reserved server random and a nonzero shared secret suffice for
the actual server to answer the builder's record. No hypothesis about the
server's selection, certificate, signature, or protected bytes is needed. -/
public theorem offer_sent (derive : Issuance.Derive) (ω : Tape) (hw : law.support ω)
    (fresh : ¬ Reserved ω) (r sid a b : Vector UInt8 32)
    (coins : (ω.1.2.drop 32).take 32 = b.toList)
    (nz : Spec.X25519.isAllZero (Spec.X25519.sharedSecret b (Spec.X25519.publicKey a)) = false) :
    ∃ client bs, Runs (buildClientHello (profile (issuer derive) ω.1.1).cfg)
      [.action (.draw .publicDrbg 32) r.toList,.action (.draw .publicDrbg 32) sid.toList,
       .action (.draw .privateDrbg 32) a.toList] (client,bs) [] ∧
      bs.length = 186 ∧
      ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0
        (Framing.handshakeRecord 0x0301 bs)).2.1 ≠ [] := by
  have hs := ((support ω).mp hw).1.1
  obtain ⟨client,bs,d,built,len,sel,eq,peer⟩ := offer_selected derive ω.1.1 hs r sid a
  refine ⟨client,bs,built,len,?_⟩
  rw [receive_selected derive ω sel]
  obtain ⟨_,_,ok⟩ := selected_offer sel
  have can : ∀ offer entry, Service.Selected {pending := Framing.handshakeRecord 0x0301 bs}
      d offer entry → Channel.serverExchange d.group entry.key_exchange.items
        (((initial ω.1).coins.val.drop 32).take (Channel.serverWidth d.group)) ≠ none := by
    intro offer entry parsed
    rw [ok.shape.group,peer offer entry parsed, initial_coins ω hw,
      show Channel.serverWidth NamedGroup.x25519 = 32 by rfl,coins]
    exact server_key a b nz
  have ordinary : (initial ω.1).coins.val.take 32 ≠ helloRetryRequestRandom.toList := by
    rw [initial_coins ω hw]; exact fresh
  have ready := built
  rw [eq] at ready
  have width := (protocol_of_build derive (initial ω.1) hs rfl sel ordinary ready can).1
  intro empty
  have h : 0 = 616 := (congrArg List.length empty).symm.trans width
  contradiction

end TlsAuthentication.Witness.Site.Example
