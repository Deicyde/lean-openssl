module

public import TlsAuthentication.Witness.PublicFrontProof
public import TlsAuthentication.Witness.ClientFinish
public import X25519LadderTheorems
import all TlsAuthentication.Witness.Flight
import all TlsAuthentication.Witness.PublicFrontProof
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Wire
import all tls.ClientComp
import all tls.Messages.HelloChecks
import all tls.Messages.KeyExchange
import all tls.Messages.Extensions
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.KeySchedule
import all Endian

/-! # Reading the actual ServerHello and agreeing on the direct-flight transcript -/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

private theorem field {α : Type} [Codec α] [LawfulCodec α] (x : α) (bs : Bytes) :
    decodeField α (Codec.encode x ++ bs) = .ok (x,bs) := by
  rw [decodeField,(LawfulCodec.decode_eq_some_iff _ x bs).mpr rfl]
  rfl

private theorem whole {α : Type} [Codec α] [LawfulCodec α] (x : α) :
    decodeWhole α (Codec.encode x) = .ok x := by
  rw [decodeWhole,(LawfulCodec.decodeExact_eq_some_iff _ x).mpr rfl]
  rfl

private theorem ext_first (ch : ClientHello)
    (hv : ExtensionType.supported_versions ∈ sentExtensionTypes ch) :
    extensionAlert (sentExtensionTypes ch) .server_hello [] ExtensionType.supported_versions =
      none := by
  have used := List.contains_iff_mem.mpr hv
  unfold extensionAlert
  simp only [used,Bool.not_true,Bool.and_false,Bool.false_and, Bool.false_eq_true,↓reduceIte]
  rfl

private theorem ext_second (ch : ClientHello)
    (hk : ExtensionType.key_share ∈ sentExtensionTypes ch) :
    extensionAlert (sentExtensionTypes ch) .server_hello [ExtensionType.supported_versions]
      ExtensionType.key_share = none := by
  have used := List.contains_iff_mem.mpr hk
  unfold extensionAlert
  simp only [used,Bool.not_true,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem ext_read (ch : ClientHello) (s : Bytes) (hs : s.length = 32)
    (hv : ExtensionType.supported_versions ∈ sentExtensionTypes ch)
    (hk : ExtensionType.key_share ∈ sentExtensionTypes ch) :
    readExtensions (sentExtensionTypes ch) .server_hello
      ([0,43,0,2,3,4,0,51,0,36,0,29,0,32] ++ s) = .ok [ver,shareExt s hs] := by
  let rest := [0,51,0,36,0,29,0,32] ++ s
  have snd : Codec.encode (shareExt s hs) = rest := by
    have bytes := extensions_encoded s hs
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
      show Codec.encode ver = [0,43,0,2,3,4] by decide +kernel] at bytes
    exact List.append_cancel_left (show ([0,43,0,2,3,4] : Bytes) ++ Codec.encode (shareExt s hs) =
      [0,43,0,2,3,4] ++ rest from bytes)
  have h1 : decodeField Extension ([0,43,0,2,3,4] ++ rest) = .ok (ver,rest) := by
    rw [← show Codec.encode ver = [0,43,0,2,3,4] by decide +kernel,field]
  have h2 : decodeField Extension rest = .ok (shareExt s hs,[]) := by
    simpa only [List.append_nil,snd] using field (shareExt s hs) []
  have len : (([0,43,0,2,3,4,0,51,0,36,0,29,0,32] : Bytes) ++ s).length = 46 := by
    rw [List.length_append,hs]; rfl
  rw [readExtensions,len]
  have e1 : extensionAlert (sentExtensionTypes ch) .server_hello [] ver.extension_type = none :=
    ext_first ch hv
  have e2 : extensionAlert (sentExtensionTypes ch) .server_hello [ver.extension_type]
      (shareExt s hs).extension_type = none := ext_second ch hk
  change readExtensions.go _ _ 46 [] (0 :: 43 :: 0 :: 2 :: 3 :: 4 :: rest) = _
  rw [readExtensions.go] <;> try (intro hn; contradiction)
  erw [h1]
  simp only [bind,Except.bind,e1]
  have go : readExtensions.go (sentExtensionTypes ch) .server_hello 45 [ver.extension_type]
      rest = .ok [shareExt s hs] := by
    change readExtensions.go _ _ 45 _ (0 :: 51 :: 0 :: 36 :: 0 :: 29 :: 0 :: 32 :: s) = _
    rw [readExtensions.go] <;> try (intro hn; contradiction)
    erw [h2]
    simp only [bind,Except.bind,e2]
    rfl
  rw [go]
  rfl

private theorem server_fields (client : Hello) (r : Random) (s : Bytes) (hs : s.length = 32)
    (hi : client.offer.legacy_session_id.items.length = 32)
    (fresh : r ≠ helloRetryRequestRandom)
    (hv : ExtensionType.supported_versions ∈ sentExtensionTypes client.offer)
    (hk : ExtensionType.key_share ∈ sentExtensionTypes client.offer) :
    readHello client (helloBody r.toList client.offer.legacy_session_id.items s) =
      .ok ⟨ProtocolVersion.tls1_2,r,client.offer.legacy_session_id.items,
        CipherSuite.TLS_AES_128_GCM_SHA256,0,[ver,shareExt s hs]⟩ := by
  let sid := client.offer.legacy_session_id.items
  let block := ([0,43,0,2,3,4,0,51,0,36,0,29,0,32] : Bytes) ++ s
  have size : block.length = 46 := by unfold block; rw [List.length_append,hs]; rfl
  let ext : opaque<0..2^16-1> := opaqueOf block (by rw [size]; decide)
  let id : opaque<0..2^8-1> := opaqueOf sid (by unfold sid; rw [hi]; decide)
  let b := [0,46] ++ block
  let tail := [0x13,1,0] ++ b
  let after := [32] ++ sid ++ tail
  have random : decodeField Random (r.toList ++ after) = .ok (r,after) := field r after
  have idenc : Codec.encode id = [32] ++ sid := by
    change id.encode = _
    rw [vec_bytes,opaque_bytes]
    change prefixBytes (2^8-1) client.offer.legacy_session_id.items.length ++ sid = _
    rw [hi,show prefixBytes (2^8-1) 32 = [32] by decide +kernel]
  have extenc : Codec.encode ext = b := by
    change ext.encode = _
    rw [vec_bytes,opaque_bytes]
    change prefixBytes (2^16-1) block.length ++ block = _
    rw [size,show prefixBytes (2^16-1) 46 = [0,46] by decide +kernel]
  have idread : decodeField opaque<0..2^8-1> after = .ok (id,tail) := by
    unfold after; rw [← idenc,field]
  have extread : decodeWhole opaque<0..2^16-1> b = .ok ext := by
    rw [← extenc,whole]
  have v : decodeField ProtocolVersion (helloBody r.toList sid s) =
      .ok (ProtocolVersion.tls1_2,r.toList ++ after) := by
    simp only [helloBody,after,tail,b,block,List.append_assoc]
    rfl
  have retry : identifiesRetry ProtocolVersion.tls1_2 r.toList = false := by
    simp [identifiesRetry,fresh]
  have short : decide (id.items.length ≤ 32) = true := decide_eq_true (Nat.le_of_eq hi)
  have cs : decodeField CipherSuite tail = .ok (CipherSuite.TLS_AES_128_GCM_SHA256,0 :: b) := rfl
  have compress : decodeField UInt8 (0 :: b) = .ok (0,b) := rfl
  have empty : b.isEmpty = false := rfl
  have ans : readExtensions (sentExtensionTypes client.offer) .server_hello ext.items =
      .ok [ver,shareExt s hs] := ext_read _ _ _ hv hk
  change readHello client (helloBody r.toList sid s) = _
  simp only [readHello,v,bind,Except.bind,random,retry,Bool.not_false,Bool.true_or,
    check,↓reduceIte,idread,short,cs,compress,empty,Bool.false_and,Bool.false_eq_true,
    extread,Functor.map,Except.map,ans]
  rfl

private theorem fixed32 (a : Vector UInt8 32) : Channel.fixed 32 a.toList = some a := by
  unfold Channel.fixed
  rw [dite_eq_left Vector.length_toList]
  exact congrArg some (Vector.toList_inj.mp (by simp))

private theorem vector32 (a : Vector UInt8 32) : vector32? a.toList = some a := by
  unfold vector32?
  rw [dite_eq_left Vector.length_toList]
  exact congrArg some (Vector.toList_inj.mp (by simp))

/-- Client and server have generated the corresponding X25519 public keys.
The server checks the all-zero case before emitting a flight. -/
public theorem client_agrees {a : Vector UInt8 32} {coins share shared : Bytes}
    (exchange : Channel.serverExchange NamedGroup.x25519 (Spec.X25519.publicKey a).toList
      coins = some (share,shared)) :
    PrivateKey.sharedSecret (.x25519 a) share = some shared := by
  rw [Channel.serverExchange,ite_eq_left rfl] at exchange
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,fixed32,Option.some.injEq] at exchange
  obtain ⟨b,_,_,rfl,result⟩ := exchange
  split at result
  · contradiction
  · rename_i nonzero
    cases result
    rw [PrivateKey.sharedSecret,vector32,Option.bind_some]
    simp only [Spec.X25519.sharedSecret_agreement a b,nonzero,Bool.false_eq_true,↓reduceIte]

private theorem encoded_offer (client : Hello) (m : Handshake)
    (direct : client.retry = none)
    (tag : m.msg_type = HandshakeType.client_hello)
    (enc : client.first.encode = m.body.items) :
    client.encodings = some [Codec.encode m] := by
  have vec : vectorOf? m.body.items = some m.body := by
    rw [vectorOf?,dite_eq_left ⟨m.body.floor_le,m.body.le_ceiling⟩]
  have hs : handshake? HandshakeType.client_hello client.first.encode = some (Codec.encode m) := by
    rw [handshake?,enc,← tag,vec]
    rfl
  simp only [Hello.encodings,hs,direct,bind,Option.bind]
  rfl

private theorem check_hello (ch : ClientHello) (r : Random) (s : Bytes) (hs : s.length = 32)
    (hg : NamedGroup.x25519 ∈ offeredGroups ch)
    (hc : (offeredShares ch).any (fun e => e.group == NamedGroup.x25519) = true)
    (ha : CipherSuite.TLS_AES_128_GCM_SHA256 ∈ ch.cipher_suites.items) :
    checkServerHello ch none true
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

private theorem negotiate (client : Hello) (peer : KeyShareEntry)
    (s shared : Bytes) (hs : s.length = 32) (a : Vector UInt8 32)
    (lookup : client.keys.find? (fun k => k.1.group == NamedGroup.x25519) =
      some (peer, .x25519 a))
    (sharedKey : PrivateKey.sharedSecret (.x25519 a) s = some shared) :
    negotiateShare client CipherSuite.TLS_AES_128_GCM_SHA256 (shareEntry s hs) =
      .ok (Direct.suite,shared) := by
  have cipher : Spec.Tls13.cipherSuiteOf? CipherSuite.TLS_AES_128_GCM_SHA256 =
      some Direct.suite := rfl
  simp only [negotiateShare,cipher,shareEntry,opaqueOf,lookup,sharedKey]
  rfl

/-- The actual client reads a complete ServerHello, including its extension
checks, key lookup, X25519 agreement, and transcript initialization. -/
public theorem server_hello_ok {p : PublicInput} {slot : Service.Slot} {d : Service.Draft}
    {ch : ClientHello} {peer : KeyShareEntry} {client : Hello} {a : Vector UInt8 32}
    {r coins share shared : Bytes} (ok : Parsed p slot d ch peer)
    (first : client.first = ch) (direct : client.retry = none)
    (lookup : client.keys.find? (fun k => k.1.group == NamedGroup.x25519) =
      some (peer, .x25519 a))
    (pub : peer.key_exchange.items = (Spec.X25519.publicKey a).toList)
    (hr : r.length = 32) (fresh : r ≠ helloRetryRequestRandom.toList)
    (exchange : Channel.serverExchange d.group peer.key_exchange.items coins =
      some (share, shared)) :
    let m := front.hello slot d r share
    readServerHello client m = ClientComp.pure (Direct.initialSession d ch m shared) := by
  have len : share.length = 32 := by
    have ex := exchange
    rw [ok.shape.group,Channel.serverExchange,ite_eq_left rfl] at ex
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ex
    obtain ⟨_,_,_,_,h⟩ := ex
    split at h
    · contradiction
    · cases h; exact Vector.length_toList
  rw [ok.shape.group,pub] at exchange
  have agreement := client_agrees exchange
  have negotiated := negotiate client peer share shared len a lookup agreement
  have offer : client.offer = ch := by rw [Hello.offer,direct]; exact first
  have enc := encoded_offer client d.offer direct ok.shape.start
    (by rw [first]; exact ok.chosen.2.2.1)
  let rr : Random := ⟨r.toArray,by simpa using hr⟩
  have vec : rr.toList = r := by simp [rr]
  have ne : rr ≠ helloRetryRequestRandom :=
    fun eq => fresh (vec.symm.trans (congrArg Vector.toList eq))
  let m := front.hello slot d r share
  have boundary : m.endsRecord = true := by
    unfold m; rw [hello_format ok.chosen.2.1 ok.sid hr len]
  have body : m.body.items = helloBody rr.toList client.offer.legacy_session_id.items share := by
    unfold m; rw [hello_format ok.chosen.2.1 ok.sid hr len, offer, vec]
    rfl
  have read := server_fields client rr share len (by rw [offer]; exact ok.sid) ne
    (by rw [offer]; exact ok.versions) (by rw [offer]; exact ok.shares)
  rw [← body,offer] at read
  have group := ok.chosen.2.2.2.2.2.1
  have found := ok.chosen.2.2.2.2.2.2.1
  rw [ok.shape.group] at group found
  have any : (offeredShares ch).any (fun e => e.group == NamedGroup.x25519) = true :=
    List.any_eq_true.mpr ⟨peer,List.mem_of_find?_eq_some found,
      List.find?_some (p := fun e : KeyShareEntry => e.group == NamedGroup.x25519) found⟩
  have checked := check_hello ch rr share len group any ok.cipher
  have retry : identifiesRetry ProtocolVersion.tls1_2 rr.toList = false := by
    simp [identifiesRetry,ne]
  have unequal : (rr == helloRetryRequestRandom) = false := by simp [ne]
  change readServerHello client m = _
  simp only [readServerHello,read,Bind.bind,ClientComp.bind,MonadLift.monadLift,monadLift,
    liftM,HelloFields.isRetry,retry,Bool.false_eq_true,↓reduceIte,direct,Option.map_none,
    offer,boundary,checked,negotiated,enc,unequal,Pure.pure]
  rfl

end TlsAuthentication.Witness.Site.Example
