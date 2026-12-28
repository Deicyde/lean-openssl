module

public import TlsAuthentication.Foundations.PathLedger
import all TlsAuthentication.Foundations.PathIndex
import all TlsAuthentication.Foundations.PathSourceBytes
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Reading the actual CertificateEntry rows from a Certificate body

After a successful parse, extension checks and the client's own offer
are unnecessary for *locating* entries. Keep each original BER encoding
next to its decoded certificate, skipping exactly its extension block.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

public abbrev Row := Spec.X509.Certificate × Bytes

private def entries : Nat → Bytes → List Row
  | _, [] => []
  | 0, _ :: _ => []
  | fuel+1, bs =>
    match Codec.decode (α := Vec UInt8 0 (2^24-1)) bs with
    | none => []
    | some (der,rest) =>
      match Spec.X509.decode der.items, Codec.decode (α := Vec UInt8 0 (2^16-1)) rest with
      | some c, some (_,tail) => (c,der.items) :: entries fuel tail
      | _, _ => []

public def scan (body : Bytes) : List Row :=
  match Codec.decode (α := UInt8) body with
  | none => []
  | some (_,rest) =>
    match Codec.decodeExact (α := Vec UInt8 1 (2^24-1)) rest with
    | none => []
    | some list => entries list.items.length list.items

private theorem entries_exact {sent : List ExtensionType} {fuel : Nat}
    {bs : Bytes} {certs : List Spec.X509.Certificate}
    (h : certificateEntries sent fuel bs = .ok certs) :
    (entries fuel bs).map Prod.fst = certs ∧
      ∀ p ∈ entries fuel bs, Spec.X509.decode p.2 = some p.1 ∧
        ∃ field : Vec UInt8 0 (2^24-1), p.2 = field.items ∧ Codec.encode field <:+: bs := by
  induction fuel generalizing bs certs with
  | zero =>
    cases bs <;> rw [certificateEntries] at h <;> cases h
    simp [entries]
  | succ n ih =>
    cases bs with
    | nil => rw [certificateEntries] at h; cases h; simp [entries]
    | cons b bs =>
      rw [certificateEntries] at h
      case x_2 => simp
      obtain ⟨⟨der,rest⟩,d,h⟩ := bind_ok h
      obtain ⟨leaf,hc,h⟩ := bind_ok h
      obtain ⟨⟨block,tail⟩,ext,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨others,parsed,h⟩ := bind_ok h
      cases h
      unfold decodeField at d ext
      have bytes : Codec.encode der ++ rest = b :: bs :=
        (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok d)
      have skip : Codec.encode block ++ tail = rest :=
        (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok ext)
      obtain ⟨same,covered⟩ := ih parsed
      rw [entries,elim_ok d]
      case x_2 => simp
      simp only [der_ok hc,elim_ok ext]
      refine ⟨by rw [List.map_cons,same],?_⟩
      intro p mem
      rw [← bytes]
      rcases List.mem_cons.mp mem with rfl | more
      · exact ⟨der_ok hc,der,rfl,List.infix_append_left⟩
      obtain ⟨decoded,field,eq,inside⟩ := covered p more
      rw [← skip]
      exact ⟨decoded,field,eq,(inside.trans List.infix_append_right).trans List.infix_append_right⟩

public theorem scan_exact {s : Session} {msg : Handshake} {certs : List Spec.X509.Certificate}
    (h : parseServerCertificates s msg = .ok certs) :
    (scan msg.body.items).map Prod.fst = certs ∧
    ∀ p ∈ scan msg.body.items, Spec.X509.decode p.2 = some p.1 ∧ AtOffset msg.body.items p.2 := by
  unfold parseServerCertificates readCertificateEntries at h
  obtain ⟨⟨ctx,rest⟩,hc,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨list,hl,ran⟩ := bind_ok h
  unfold decodeField at hc
  unfold decodeWhole at hl
  have body : Codec.encode ctx ++ rest = msg.body.items :=
    (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok hc)
  have contents : Codec.encode list = rest :=
    (LawfulCodec.decodeExact_eq_some_iff _ _).mp (elim_ok hl)
  obtain ⟨same,covered⟩ := entries_exact ran
  simp only [scan,elim_ok hc,elim_ok hl]
  refine ⟨same,?_⟩
  intro p mem
  obtain ⟨decoded,field,eq,inside⟩ := covered p mem
  have full : Codec.encode field <:+: msg.body.items := by
    rw [← body,← contents]
    exact (inside.trans (items_in_encoding list)).trans List.infix_append_right
  exact ⟨decoded,by rw [eq]; exact ⟨(items_in_encoding field).trans full,at_field full⟩⟩

end TlsAuthentication.Foundations.Authority.Cut
