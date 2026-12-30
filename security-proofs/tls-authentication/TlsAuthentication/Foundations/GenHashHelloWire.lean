module

public import TlsAuthentication.Foundations.AlignRandom
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Wire
import all tls.Wire.Presentation

/-! # The nonce position in an encoded first ClientHello

The header depends on the body length and the fixed legacy version.
Only the 32 random bytes vary between first offers with a common
configuration, session identifier and key-share entries.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation
open Witness.Site.Direct

private def afterRandom (ch : ClientHello) : Bytes :=
  Codec.encode ch.legacy_session_id ++ (Codec.encode ch.cipher_suites ++
    (Codec.encode ch.legacy_compression_methods ++ (ch.extensions.map Codec.encode).getD []))

private def beforeRandom (ch : ClientHello) : Bytes :=
  [HandshakeType.client_hello,UInt8.ofNat (ch.encode.length / 65536),
    UInt8.ofNat (ch.encode.length / 256),UInt8.ofNat ch.encode.length] ++
    Codec.encode ch.legacy_version

private theorem body_parts (ch : ClientHello) :
    ch.encode = Codec.encode ch.legacy_version ++ ch.random.toList ++ afterRandom ch := by
  unfold ClientHello.encode
  change (Codec.encode ch.legacy_version ++ (ch.random.toList ++
    (Codec.encode ch.legacy_session_id ++ (Codec.encode ch.cipher_suites ++
      Codec.encode ch.legacy_compression_methods)))) ++ (ch.extensions.map Codec.encode).getD [] = _
  simp only [List.append_assoc,afterRandom]

private theorem wire_parts {ch : ClientHello} {bs : Bytes}
    (h : handshake? HandshakeType.client_hello ch.encode = some bs) :
    bs.take 6 = beforeRandom ch ∧ bs.drop 38 = afterRandom ch ∧
      bs = bs.take 6 ++ ch.random.toList ++ bs.drop 38 := by
  have front : (beforeRandom ch).length = 6 := by
    rw [beforeRandom,Framing.encode16]
    rfl
  have endRandom : (beforeRandom ch ++ ch.random.toList).length = 38 := by
    rw [List.length_append,front,Vector.length_toList]
  have assembled : bs = beforeRandom ch ++ ch.random.toList ++ afterRandom ch := by
    obtain ⟨body,hm,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [encoded,Wire.bytes,Wire.frame]
    dsimp only
    rw [Framing.items_of hm,beforeRandom]
    conv => lhs; arg 2; rw [body_parts]
    simp only [List.append_assoc]
  have head : bs.take 6 = beforeRandom ch := by
    rw [assembled,List.append_assoc,List.take_left' front]
  have tail : bs.drop 38 = afterRandom ch := by
    rw [assembled,List.drop_left' endRandom]
  exact ⟨head,tail,by rw [head,tail,assembled]⟩

private theorem same_header (ch : ClientHello) (r : Random) :
    beforeRandom ch = beforeRandom {ch with random := r} := by
  have len : ch.encode.length = (ClientHello.encode {ch with random := r}).length := by
    rw [body_parts,body_parts {ch with random := r}]
    simp only [List.length_append,Vector.length_toList]
    rfl
  unfold beforeRandom
  rw [len]

set_option maxHeartbeats 800000 in
private theorem paired_offers {cfg : Config} {r s : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {ch ch' : ClientHello} {bs bs' : Bytes}
    (left : makeOffer cfg r sid shares none = some (ch,bs))
    (right : makeOffer cfg s sid shares none = some (ch',bs')) :
    ch.random = r ∧ ch' = {ch with random := s} ∧
    handshake? HandshakeType.client_hello ch.encode = some bs ∧
    handshake? HandshakeType.client_hello ch'.encode = some bs' := by
  unfold makeOffer at left right
  iterate 18
    obtain ⟨x,hx,left⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨y,hy,right⟩ := Option.bind_eq_some_iff.mp right
    have same := Option.some.inj (hx.symm.trans hy)
    subst y
  obtain ⟨_,enc,left⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨_,enc',right⟩ := Option.bind_eq_some_iff.mp right
  cases left
  cases right
  exact ⟨rfl,rfl,enc,enc'⟩

private theorem offer_nonce {cfg : Config} {r s : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {ch ch' : ClientHello} {bs bs' : Bytes}
    (left : makeOffer cfg r sid shares none = some (ch,bs))
    (right : makeOffer cfg s sid shares none = some (ch',bs')) :
    bs.take 6 = bs'.take 6 ∧ bs.drop 38 = bs'.drop 38 ∧
      bs = bs.take 6 ++ r.toList ++ bs.drop 38 := by
  obtain ⟨rnd,rfl,one,two⟩ := paired_offers left right
  obtain ⟨a,b,c⟩ := wire_parts one
  obtain ⟨x,y,_⟩ := wire_parts two
  exact ⟨a.trans ((same_header ch s).trans x.symm),b.trans y.symm,rnd ▸ c⟩

end TlsAuthentication.Foundations.Generator.Machine
