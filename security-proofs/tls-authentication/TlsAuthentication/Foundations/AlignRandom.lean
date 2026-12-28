module

public import TlsAuthentication.Foundations.AlignOmission
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation

/-! # Trace origin of the 32 challenged bytes in the first ClientHello -/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation
open Witness.Site.Direct

private theorem random_of_encoding (ch : ClientHello) {bs : Bytes}
    (ok : handshake? HandshakeType.client_hello ch.encode = some bs) :
    (bs.drop 6).take 32 = ch.random.toList := by
  obtain ⟨body, hm, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [encoded, Wire.bytes, Wire.frame]
  dsimp only
  rw [Framing.items_of hm]
  have fields : ∃ tail, ch.encode = Codec.encode ch.legacy_version ++ (ch.random.toList ++ tail) := by
    unfold ClientHello.encode
    change ∃ tail, (Codec.encode ch.legacy_version ++ (ch.random.toList ++
      (Codec.encode ch.legacy_session_id ++ (Codec.encode ch.cipher_suites ++
        Codec.encode ch.legacy_compression_methods)))) ++ (ch.extensions.map Codec.encode).getD [] = _
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨tail, front⟩ := fields
  rw [front, Framing.encode16]
  change (ch.random.toList ++ tail).take 32 = _
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

private theorem random_of_offer {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {ch : ClientHello} {bs : Bytes}
    (h : makeOffer cfg random sid shares none = some (ch,bs)) :
    (bs.drop 6).take 32 = random.toList := by
  unfold makeOffer at h
  iterate 18 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, encodedOffer, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact random_of_encoding _ encodedOffer

/-- The prefix extracted for the digest challenge is exactly the answer
to the first public draw, also on a run with idealized host randomness. -/
public theorem ideal_first_draw {cfg : Config} {t : Trace} {w : Flight} {b : Wire}
    (body : w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs)) :
    ∃ rest, t = .action (.draw .publicDrbg 32) (firstRandom b) :: rest := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, ⟨_, _, built, _⟩, _⟩, _⟩ := body
  unfold buildClientHello at built
  obtain ⟨bytes, rest, draw, built⟩ := Runs.bind_iff.mp built
  obtain ⟨_, _, _, built⟩ := Runs.bind_iff.mp built
  obtain ⟨_, _, _, built⟩ := Runs.bind_iff.mp built
  obtain ⟨_, _, vec, built⟩ := Runs.bind_iff.mp built
  obtain ⟨⟨offer, bs⟩, _, ok, built⟩ := Runs.bind_iff.mp built
  cases built
  have rnd := random_of_offer (Framing.succeeds ok)
  have valid := Framing.succeeds vec
  unfold vector32? at valid
  split at valid
  · cases valid
    simp only [Vector.toList_mk] at rnd
    refine ⟨rest, ?_⟩
    rw [firstRandom, rnd]
    exact Runs.perform_iff.mp draw
  · contradiction

end TlsAuthentication.Foundations.Origins
