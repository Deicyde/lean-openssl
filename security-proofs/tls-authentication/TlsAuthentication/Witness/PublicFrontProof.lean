module
public import TlsAuthentication.Witness.PublicFront
public import tls.WireTheorems
import all TlsAuthentication.Witness.Example
import all TlsAuthentication.Foundations.Channel
import all tls.Messages.KeyExchange
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Wire
import all tls.ClientComp
import all tls.Messages.HelloChecks
import all tls.Messages.Validation
import all tls.Messages.Extensions
import all tls.Records.Protection
import all tls.Config
import all tls.KeySchedule
import all Endian
import all X509

/-! # The public selector and response formats -/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation


local instance : LawfulCodec CertificateEntry :=
  LawfulCodec.ofFields (β := CertificateEntry) (fun e => (e.cert_data, e.extensions))
    (fun p => ⟨p.1, p.2⟩) (fun _ => rfl) (fun _ => rfl)
local instance : LawfulCodec Spec.TlsClient.Certificate :=
  LawfulCodec.ofFields (β := Spec.TlsClient.Certificate)
    (fun c => (c.certificate_request_context, c.certificate_list))
    (fun p => ⟨p.1, p.2⟩) (fun _ => rfl) (fun _ => rfl)
local instance : LawfulCodec KeyShareEntry :=
  LawfulCodec.ofFields (β := KeyShareEntry)
    (fun e => (e.group, e.key_exchange)) (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl) (fun _ => rfl)
local instance : LawfulCodec ServerHello :=
  LawfulCodec.ofFields (β := ServerHello)
    (fun s => (s.legacy_version, s.random, s.legacy_session_id_echo, s.cipher_suite,
      s.legacy_compression_method, s.extensions))
    (fun (v,r,s,c,m,e) => ⟨v,r,s,c,m,e⟩)
    (fun _ => rfl) (by rintro ⟨_,_,_,_,_,_⟩; rfl)

private def prefixBytes (ceiling n : Nat) : Bytes :=
  Spec.Endian.beFixedBytes (lengthFieldWidth ceiling)
    ⟨n % UInt8.size ^ lengthFieldWidth ceiling, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

private theorem vec_bytes {α : Type} [Codec α] {f c : Nat} (v : Vec α f c) :
    v.encode = prefixBytes c v.contents.length ++ v.contents := rfl

private theorem opaque_bytes {n m : Nat} (b : Vec UInt8 n m) :
    b.contents = b.items := List.flatMap_singleton' _

private def entry (der : Bytes) (h : der.length = 274) : CertificateEntry :=
  ⟨opaqueOf der (by rw [h]; decide), ⟨[], by decide, by decide⟩⟩

private theorem entry_encoded (der : Bytes) (h : der.length = 274) :
    Codec.encode (entry der h) = [0,1,18] ++ der ++ [0,0] := by
  change (entry der h).cert_data.encode ++ (entry der h).extensions.encode = _
  have octets : (entry der h).cert_data.contents = der := opaque_bytes _
  have empty : (entry der h).extensions.contents = [] := rfl
  simp only [vec_bytes,octets,empty,h,List.length_nil,
    show prefixBytes (2^24-1) 274 = [0,1,18] by decide +kernel,
    show prefixBytes (2^16-1) 0 = [0,0] by decide +kernel,List.append_nil]

private theorem entry_len (der : Bytes) (h : der.length = 274) :
    ([entry der h].flatMap Codec.encode).length = 279 := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, entry_encoded, List.length_append,
    h, List.length_cons, List.length_nil]

private def certificate (der : Bytes) (h : der.length = 274) : Spec.TlsClient.Certificate :=
  ⟨opaqueOf [] (by decide), ⟨[entry der h], by rw [entry_len]; decide, by rw [entry_len]; decide⟩⟩

private theorem cert_encoded (der : Bytes) (h : der.length = 274) :
    Codec.encode (certificate der h) = (certMessage der h).body.items := by
  let c := certificate der h
  have k : c.certificate_list.contents = [0,1,18] ++ der ++ [0,0] := by
    simp only [c,certificate, Vec.contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,entry_encoded]
  change c.certificate_request_context.encode ++ c.certificate_list.encode = _
  have empty : c.certificate_request_context.contents = [] := rfl
  have l : c.certificate_list.contents.length = 279 := entry_len der h
  rw [vec_bytes,vec_bytes,empty,l,k,show prefixBytes (2^8-1) ([] : Bytes).length = [0] by decide +kernel,
    show prefixBytes (2^24-1) 279 = [0,1,23] by decide +kernel]
  rfl

public theorem cert_decoded (der : Bytes) (h : der.length = 274) :
    ∃ c head, Codec.decodeExact (α := Spec.TlsClient.Certificate) (certMessage der h).body.items = some c ∧
      c.certificate_request_context.items = [] ∧ c.certificate_list.items = [head] ∧
      head.cert_data.items = der ∧ head.extensions.items = [] :=
  ⟨certificate der h, entry der h, (LawfulCodec.decodeExact_eq_some_iff _ _).mpr (cert_encoded der h),
    rfl,rfl,rfl,rfl⟩

private theorem named {ch : ClientHello} {host : Bytes} (h : offeredName ch = some host) :
    Service.Names ch host := by
  unfold offeredName at h
  split at h
  · rename_i e he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨names,hdecode,h⟩ := h
    split at h
    · rename_i i hi
      split at h
      · exact ⟨e,names,i,he,hdecode,hi,by assumption,Option.some.inj h⟩
      · contradiction
    · contradiction
  · contradiction

public structure Parsed (p : PublicInput) (slot : Service.Slot) (d : Service.Draft)
    (ch : ClientHello) (client : KeyShareEntry) : Prop where
  shape : Direct.Shape slot d
  chosen : Service.Selected slot d ch client
  sid : ch.legacy_session_id.items.length = 32
  cipher : CipherSuite.TLS_AES_128_GCM_SHA256 ∈ ch.cipher_suites.items
  versions : ExtensionType.supported_versions ∈ sentExtensionTypes ch
  shares : ExtensionType.key_share ∈ sentExtensionTypes ch
  ext : d.extensions = extMessage
  leaf : ∃ g ∈ p.directory, ∃ der : Bytes, ∃ h : der.length = 274,
    p.publicCertificates[g.certificateIndex]? = some der ∧ d.key = g.key ∧ d.name = g.name ∧
    d.certificate = certMessage der h

public theorem selected_offer {p : PublicInput} {slot : Service.Slot} {d : Service.Draft}
    (h : front.select p slot = some d) : ∃ ch client, Parsed p slot d ch client := by
  simp only [front, selectOffer] at h
  cases hr : slot.retry with
  | some retry => simp [hr] at h
  | none =>
    simp only [hr,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨m,_,ch,read,g,hg,der,hder,h⟩ := h
    split at h
    · rename_i width
      split at h
      · rename_i yes
        obtain ⟨frame,len,tag,wire,sid,sni,group,scheme,cipher,versions,shares,found⟩ := yes
        obtain ⟨client,hit⟩ := Option.isSome_iff_exists.mp found
        cases h
        refine ⟨ch,client,⟨hr,rfl,rfl,tag,rfl,rfl,rfl,rfl,rfl,by change (Wire.bytes extMessage.toHandshake).length ≤ _; decide +kernel,?_⟩,
          ⟨?_,read,wire,named sni,by exact (show NamedGroup.x25519 ∈ supportedGroups by decide +kernel),group,hit,scheme,by exact (show SignatureScheme.ed25519 ∈ supportedSignatureAlgorithms by decide +kernel),
            by exact (show schemeIsLegalInCertificateVerify SignatureScheme.ed25519 = true by decide +kernel),fun _ _ ht => by rw [hr] at ht; contradiction⟩,sid,cipher,versions,shares,
          rfl, g, (List.head?_eq_some_iff.mp hg).elim (fun _ he => he ▸ List.mem_cons_self),der,width,hder,rfl,rfl,rfl⟩
        · change (Wire.bytes (certMessage der width).toHandshake).length ≤ _
          simp only [Wire.bytes,Wire.frame,certMessage,opaqueOf,List.length_append,
            List.length_cons,List.length_nil,width]
          decide +kernel
        · rw [frame]
          simpa using (ClearRecords.handshake (version := 0x0301) (body := Wire.bytes m)
            (by rw [len]; decide) .nil)
      · contradiction
    · contradiction

private theorem body_length (r id s : Bytes) (hr : r.length = 32) (hi : id.length = 32)
    (hs : s.length = 32) : (helloBody r id s).length = 118 := by
  simp only [helloBody,List.length_append,List.length_cons,List.length_nil,hr,hi,hs]

public theorem hello_format {slot : Service.Slot} {d : Service.Draft}
    {ch : ClientHello} {r s : Bytes} (read : clientHelloMessage (Wire.bytes d.offer) = some ch)
    (sid : ch.legacy_session_id.items.length = 32) (hr : r.length = 32) (hs : s.length = 32) :
    front.hello slot d r s =
      ⟨⟨HandshakeType.server_hello, opaqueOf (helloBody r ch.legacy_session_id.items s)
        (by rw [body_length _ _ _ hr sid hs]; decide)⟩,true⟩ := by
  simp only [front,formatHello,read,Option.map_some,Option.getD_some,
    dite_eq_left (body_length _ _ _ hr sid hs)]

public theorem front_sizes (issue : Issuer) : Direct.Sizes issue front 616 := by
  intro seed _ slot d _ yes r s hr _ hs
  obtain ⟨ch,c,ok⟩ := selected_offer yes
  obtain ⟨g,_,der,len,_,_,_,cert⟩ := ok.leaf
  rw [Direct.size,hello_format ok.chosen.2.1 ok.sid hr hs,ok.ext,cert]
  simp only [opaqueOf,body_length _ _ _ hr ok.sid hs,extMessage,certMessage,List.length_append,
    List.length_cons,List.length_nil,len]

private theorem actual_key (derive : Issuance.Derive) (seed : Bytes) :
    ∃ c, Spec.X509.decode (chain (issuer derive) seed).leaf = some c ∧
      Spec.Keys.publicKey c.tbsCertificate.subjectPublicKeyInfo = some (key seed) := by
  let pk := Spec.Ed25519.publicKey (half seed 32)
  have proof (sk : Issuance.Seed) :
      ∃ c, Spec.X509.decode (Issuance.leaf templates sk pk).encode = some c ∧
        Spec.Keys.publicKey c.tbsCertificate.subjectPublicKeyInfo = some (key seed) :=
    ⟨_,Issuance.decode_leaf templates sk pk (leaf_format sk pk),Issuance.read_key pk⟩
  unfold chain issuer Direct.issuedSite selectIssuer selectCandidate
  split
  · exact proof (derive (half seed 0))
  · exact proof (half seed 0)

public theorem enrolled {derive : Issuance.Derive} {seed : Bytes}
    {slot : Service.Slot} {d : Service.Draft} {ch : ClientHello} {client : KeyShareEntry}
    (ok : Parsed (profile (issuer derive) seed) slot d ch client) :
    Service.Enrolled (profile (issuer derive) seed) d := by
  obtain ⟨g,mem,der,len,loc,ky,nm,cert⟩ := ok.leaf
  have eq : g = grant seed := List.mem_singleton.mp mem
  subst g
  change some (chain (issuer derive) seed).leaf = some der at loc
  cases loc
  obtain ⟨c,i,read,ctx,items,head,_⟩ := cert_decoded _ len
  obtain ⟨leaf,decoded,bound⟩ := actual_key derive seed
  refine ⟨_,mem,ky.symm,nm.symm,Nat.zero_le _,Nat.lt_succ_self _,c,i,[],leaf,
    by rw [cert]; exact read,ctx,items,?_,?_,?_⟩
  · rw [head]; rfl
  · rw [head]; exact decoded
  · rw [ky]; exact bound

private def ver : Extension :=
  ⟨ExtensionType.supported_versions, opaqueOf [3,4] (by decide)⟩
private def shareEntry (s : Bytes) (hs : s.length = 32) : KeyShareEntry :=
  ⟨NamedGroup.x25519, opaqueOf s (by rw [hs]; decide)⟩
private def shareExt (s : Bytes) (hs : s.length = 32) : Extension :=
  ⟨ExtensionType.key_share, opaqueOf ([0,29,0,32] ++ s) (by
    simp only [List.length_append,List.length_cons,List.length_nil,hs]; decide)⟩

private theorem share_encoded (s : Bytes) (hs : s.length = 32) :
    Codec.encode (shareEntry s hs) = [0,29,0,32] ++ s := by
  have octets : (shareEntry s hs).key_exchange.contents = s := opaque_bytes _
  change Codec.encode NamedGroup.x25519 ++ (shareEntry s hs).key_exchange.encode = _
  rw [vec_bytes,octets,hs,show prefixBytes (2^16-1) 32 = [0,32] by decide +kernel]
  rfl

private theorem extensions_encoded (s : Bytes) (hs : s.length = 32) :
    [ver,shareExt s hs].flatMap Codec.encode =
      [0,43,0,2,3,4,0,51,0,36,0,29,0,32] ++ s := by
  have e : Codec.encode ver = [0,43,0,2,3,4] := by decide +kernel
  have b : (shareExt s hs).extension_data.contents = [0,29,0,32] ++ s := opaque_bytes _
  have size : (shareExt s hs).extension_data.contents.length = 36 := by
    rw [b,List.length_append,hs]; rfl
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,e]
  change _ ++ (Codec.encode ExtensionType.key_share ++ (shareExt s hs).extension_data.encode) = _
  rw [vec_bytes,size,b,show prefixBytes (2^16-1) 36 = [0,36] by decide +kernel]
  rfl

private theorem ext_len (s : Bytes) (hs : s.length = 32) :
    ([ver,shareExt s hs].flatMap Codec.encode).length = 46 := by
  rw [extensions_encoded, List.length_append,hs]; rfl

private def sh (ch : ClientHello) (r : Random) (s : Bytes) (hs : s.length = 32) : ServerHello :=
  ⟨ProtocolVersion.tls1_2,r,ch.legacy_session_id,CipherSuite.TLS_AES_128_GCM_SHA256,0,
    ⟨[ver,shareExt s hs], by rw [ext_len]; decide, by rw [ext_len]; decide⟩⟩

private theorem sh_encoded (ch : ClientHello) (r : Random) (s : Bytes) (hs : s.length = 32)
    (sid : ch.legacy_session_id.items.length = 32) :
    Codec.encode (sh ch r s hs) = helloBody r.toList ch.legacy_session_id.items s := by
  have ext : (sh ch r s hs).extensions.contents =
      [0,43,0,2,3,4,0,51,0,36,0,29,0,32] ++ s := extensions_encoded _ _
  have len : (sh ch r s hs).extensions.contents.length = 46 := ext_len _ _
  change Codec.encode ProtocolVersion.tls1_2 ++ (r.toList ++ (ch.legacy_session_id.encode ++
    (Codec.encode CipherSuite.TLS_AES_128_GCM_SHA256 ++ ([0] ++
      (sh ch r s hs).extensions.encode)))) = _
  rw [vec_bytes,vec_bytes,opaque_bytes,sid,len,ext,
    show prefixBytes 32 32 = [32] by decide +kernel,
    show prefixBytes (2^16-1) 46 = [0,46] by decide +kernel]
  simp only [helloBody,List.append_assoc]
  rfl

private theorem wire_eq (m : Handshake) (len : m.body.items.length = 118) :
    Codec.encode m = Wire.bytes m := by
  change [m.msg_type] ++ m.body.encode = _
  rw [vec_bytes,opaque_bytes,len,show prefixBytes (2^24-1) 118 = [0,0,118] by decide +kernel,
    Wire.bytes,Wire.frame,len]
  rfl

private theorem share_ok (ch : ClientHello) (r : Random) (s : Bytes) (hs : s.length = 32) :
    serverShare (sh ch r s hs) = some (shareEntry s hs) := by
  change Codec.decodeExact (α := KeyShareEntry) ([0,29,0,32] ++ s) = _
  exact (LawfulCodec.decodeExact_eq_some_iff _ _).mpr (share_encoded _ _)

private theorem answers (ch : ClientHello) (s : Bytes) (hs : s.length = 32)
    (hv : ExtensionType.supported_versions ∈ sentExtensionTypes ch)
    (hk : ExtensionType.key_share ∈ sentExtensionTypes ch) :
    extensionsAnswer (sentExtensionTypes ch) .server_hello [ver,shareExt s hs] = true := by
  have v : (sentExtensionTypes ch).contains ver.extension_type = true :=
    List.contains_iff_mem.mpr hv
  have k : (sentExtensionTypes ch).contains (shareExt s hs).extension_type = true :=
    List.contains_iff_mem.mpr hk
  have h : ExtensionsValid (sentExtensionTypes ch) .server_hello [ver,shareExt s hs] := by
    refine ⟨?_, (fun h => nomatch h), ?_⟩
    · change [ExtensionType.supported_versions, ExtensionType.key_share].Nodup
      decide +kernel
    · intro e member _
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change SpecifiedFor ExtensionType.supported_versions .server_hello
        decide +kernel
      · change SpecifiedFor ExtensionType.key_share .server_hello
        decide +kernel
  simp only [extensionsAnswer,List.filter_cons,v,k,↓reduceIte,List.filter_nil,decide_eq_true h,
    List.all_cons,List.all_nil,Bool.true_or,Bool.true_and]

private theorem read_share (ch : ClientHello) (s : Bytes) (hs : s.length = 32)
    (hg : NamedGroup.x25519 ∈ offeredGroups ch)
    (hc : (offeredShares ch).any (fun e => e.group == NamedGroup.x25519) = true) :
    readServerShare ch none (some ([0,29,0,32] ++ s)) = .ok (shareEntry s hs) := by
  have field : decodeField NamedGroup ([0,29,0,32] ++ s) =
      .ok (NamedGroup.x25519, [0,32] ++ s) := rfl
  have body : decodeWhole opaque<1..2^16-1> ([0,32] ++ s) =
      .ok (shareEntry s hs).key_exchange := by
    have enc : Codec.encode (shareEntry s hs).key_exchange = [0,32] ++ s := by
      change (shareEntry s hs).key_exchange.encode = _
      rw [vec_bytes,opaque_bytes]
      change prefixBytes _ s.length ++ s = _
      rw [hs,show prefixBytes (2^16-1) 32 = [0,32] by decide +kernel]
    rw [decodeWhole, (LawfulCodec.decodeExact_eq_some_iff _ _).mpr enc]
    rfl
  have offered := List.contains_iff_mem.mpr hg
  simp only [readServerShare,field,Except.bind,bind, Except.pure,pure, hc,check,
    ↓reduceIte,body,offered]
  rfl

private theorem hello_valid (ch : ClientHello) (r : Random) (s : Bytes) (hs : s.length = 32)
    (hv : ExtensionType.supported_versions ∈ sentExtensionTypes ch)
    (hk : ExtensionType.key_share ∈ sentExtensionTypes ch)
    (hg : NamedGroup.x25519 ∈ offeredGroups ch)
    (hc : (offeredShares ch).any (fun e => e.group == NamedGroup.x25519) = true)
    (ha : CipherSuite.TLS_AES_128_GCM_SHA256 ∈ ch.cipher_suites.items) :
    serverHelloIsValid ch none (sh ch r s hs) = true := by
  have ok : checkServerHello ch none true
      ⟨ProtocolVersion.tls1_2,r,ch.legacy_session_id.items,CipherSuite.TLS_AES_128_GCM_SHA256,
        0,[ver,shareExt s hs]⟩ = .ok (shareEntry s hs) := by
    have matchId : sessionIdMatches ch ch.legacy_session_id.items = true := by
      simp [sessionIdMatches]
    have cipher : suiteWasOffered ch CipherSuite.TLS_AES_128_GCM_SHA256 = true :=
      decide_eq_true ⟨ha,ha⟩
    have versions : extensionData [ver,shareExt s hs] ExtensionType.supported_versions =
        some [3,4] := rfl
    have share : extensionData [ver,shareExt s hs] ExtensionType.key_share =
        some ([0,29,0,32] ++ s) := rfl
    simp only [checkServerHello,versions,share,matchId,cipher]
    rw [read_share ch s hs hg hc]
    rfl
  rw [serverHelloIsValid]
  change extensionsAnswer _ _ [ver,shareExt s hs] && _ = true
  rw [answers _ _ _ hv hk]
  exact congrArg (fun a : Except Failure KeyShareEntry => a.toBool) ok

private theorem hello_parsed (ch : ClientHello) (r : Random) (s : Bytes) (hs : s.length = 32)
    (hi : ch.legacy_session_id.items.length = 32) (m : Incoming)
    (tag : m.msg_type = HandshakeType.server_hello)
    (body : m.body.items = helloBody r.toList ch.legacy_session_id.items s) :
    serverHelloOf (Wire.bytes m.toHandshake) = some (sh ch r s hs) ∧
    Codec.encode (sh ch r s hs) = m.body.items := by
  have len : m.body.items.length = 118 := by
    rw [body]; exact body_length _ _ _ Vector.length_toList hi hs
  have enc := (sh_encoded ch r s hs hi).trans body.symm
  refine ⟨?_,enc⟩
  rw [serverHelloOf,(LawfulCodec.decodeExact_eq_some_iff _ _).mpr (wire_eq _ len)]
  simp only [Option.bind_some,tag,↓reduceIte]
  exact (LawfulCodec.decodeExact_eq_some_iff _ _).mpr enc

public theorem negotiated {p : PublicInput} {slot : Service.Slot} {d : Service.Draft}
    {ch : ClientHello} {client : KeyShareEntry} (ok : Parsed p slot d ch client)
    (r s : Bytes) (hr : r.length = 32) (fresh : r ≠ helloRetryRequestRandom.toList)
    (hs : s.length = 32) :
    let m := front.hello slot d r s
    m.msg_type = HandshakeType.server_hello ∧
    Service.Negotiated slot ch d.group r s m Direct.suite := by
  let rr : Random := ⟨r.toArray,by simpa using hr⟩
  have vec : rr.toList = r := by simp [rr]
  let m := front.hello slot d r s
  have tag : m.msg_type = HandshakeType.server_hello := by
    unfold m; rw [hello_format ok.chosen.2.1 ok.sid hr hs]
  have ends : m.endsRecord = true := by
    unfold m; rw [hello_format ok.chosen.2.1 ok.sid hr hs]
  have b : m.body.items = helloBody rr.toList ch.legacy_session_id.items s := by
    unfold m; rw [hello_format ok.chosen.2.1 ok.sid hr hs, vec]
    rfl
  obtain ⟨read,encode⟩ := hello_parsed ch rr s hs ok.sid m tag b
  have len : (Wire.bytes m.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength := by
    rw [Wire.bytes,Wire.frame,List.length_append,b,body_length _ _ _ Vector.length_toList ok.sid hs]
    change 4+118 ≤ Spec.Tlsrecord.maxPlaintextLength
    decide +kernel
  have group := ok.chosen.2.2.2.2.2.1
  have found := ok.chosen.2.2.2.2.2.2.1
  rw [ok.shape.group] at group found
  have any : (offeredShares ch).any (fun e => e.group == NamedGroup.x25519) = true := by
    exact List.any_eq_true.mpr ⟨client,List.mem_of_find?_eq_some found,List.find?_some (p := fun e : KeyShareEntry => e.group == NamedGroup.x25519) found⟩
  refine ⟨tag,len,ends,sh ch rr s hs,shareEntry s hs,read,encode,rfl,vec,?_,?_,share_ok _ _ _ _,
    ok.shape.group.symm,rfl,?_,Or.inl rfl⟩
  · intro eq
    exact fresh (vec.symm.trans (congrArg Vector.toList eq))
  · rw [ok.shape.direct]
    exact hello_valid ch rr s hs ok.versions ok.shares group any ok.cipher
  · rfl

public theorem front_ready (derive : Issuance.Derive) :
    Direct.Ready (issuer derive) front := by
  intro seed slot d _ h
  obtain ⟨ch,client,ok⟩ := selected_offer h
  exact ⟨ok.shape,enrolled ok,ch,client,ok.chosen,negotiated ok⟩

/-- The client's retry probe must skip every ordinary negotiated ServerHello. -/
public theorem noRetry {slot : Service.Slot} {ch : ClientHello} {group : NamedGroup}
    {r s : Bytes} {m : Incoming} {suite : Spec.Tls13.Suite}
    (ok : Service.Negotiated slot ch group r s m suite) (hello : Hello) :
    readHelloRetryRequest hello m = .ok none := by
  obtain ⟨_,_,sh,_,_,enc,_,_,fresh,_⟩ := ok
  let tail := Codec.encode (sh.legacy_session_id_echo,sh.cipher_suite,
    sh.legacy_compression_method,sh.extensions)
  have pre : Codec.decode (α := ProtocolVersion × Random) m.body.items =
      some ((sh.legacy_version,sh.random),tail) := by
    apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
    rw [← enc]
    change (Codec.encode sh.legacy_version ++ sh.random.toList) ++ tail =
      Codec.encode sh.legacy_version ++ (sh.random.toList ++ tail)
    exact List.append_assoc _ _ _
  have nr : identifiesRetry sh.legacy_version sh.random.toList = false := by
    simp [identifiesRetry,fresh]
  simp only [readHelloRetryRequest,pre,nr,Bool.false_eq_true,↓reduceIte]
  rfl

end TlsAuthentication.Witness.Site.Example
