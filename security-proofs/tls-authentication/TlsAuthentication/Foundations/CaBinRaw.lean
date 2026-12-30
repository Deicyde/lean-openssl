module

public import TlsAuthentication.Foundations.CaPathCapture
import all TlsAuthentication.Foundations.CaPathSelect
import all TlsAuthentication.Foundations.CaPathScan
import all TlsAuthentication.Foundations.DrawSourceEntries
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all X509

/-! # Certificate fields and their joint byte budget

Only the TLS length headers are needed to list the raw certificate
fields in order. A successful parse pays for four outer bytes, five
header bytes per entry, and each nonempty field. Extension contents
can only reduce the space available to certificate bytes.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.TlsClient

private def rawEntries : Nat → Bytes → List Bytes
  | _, [] => []
  | 0, _ :: _ => []
  | fuel+1, bs =>
    match Codec.decode (α := Vec UInt8 0 (2^24-1)) bs with
    | none => []
    | some (der,rest) =>
      match Codec.decode (α := Vec UInt8 0 (2^16-1)) rest with
      | some (_,tail) => der.items :: rawEntries fuel tail
      | none => []

public def rawFields (body : Bytes) : List Bytes :=
  match Codec.decode (α := UInt8) body with
  | none => []
  | some (_,rest) =>
    match Codec.decodeExact (α := Vec UInt8 1 (2^24-1)) rest with
    | none => []
    | some list => rawEntries list.items.length list.items

private theorem raw_entries {sent : List ExtensionType} {fuel : Nat}
    {bs : Bytes} {certs : List Spec.X509.Certificate}
    (h : certificateEntries sent fuel bs = .ok certs) :
    rawEntries fuel bs = (entries fuel bs).map Prod.snd ∧
    5 * (rawEntries fuel bs).length + ((rawEntries fuel bs).map List.length).sum ≤ bs.length := by
  induction fuel generalizing bs certs with
  | zero =>
    cases bs <;> rw [certificateEntries] at h <;> cases h
    exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    cases bs with
    | nil => exact ⟨rfl,Nat.le_refl _⟩
    | cons b bs =>
      rw [certificateEntries] at h
      case x_2 => simp
      obtain ⟨⟨der,rest⟩,d,h⟩ := bind_ok h
      obtain ⟨leaf,hc,h⟩ := bind_ok h
      obtain ⟨⟨block,tail⟩,ext,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨others,parsed,h⟩ := bind_ok h
      unfold decodeField at d ext
      have bytes : Codec.encode der ++ rest = b :: bs :=
        (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok d)
      have skip : Codec.encode block ++ tail = rest :=
        (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok ext)
      obtain ⟨same,bound⟩ := ih parsed
      rw [rawEntries]
      case x_2 => simp
      rw [entries,elim_ok d]
      case x_2 => simp
      simp only [der_ok hc,elim_ok ext,List.map_cons,List.length_cons,List.sum_cons]
      refine ⟨congrArg (List.cons _) same,?_⟩
      have len := congrArg List.length bytes
      rw [← skip,List.length_append,List.length_append,List.length_cons,
        Recorder.DrawSource.vec,Recorder.DrawSource.vec,
        show lengthFieldWidth (2^24-1) = 3 by decide +kernel,
        show lengthFieldWidth (2^16-1) = 2 by decide +kernel] at len
      omega

public theorem raw_fields_exact {s : Session} {msg : Handshake} {certs : List Spec.X509.Certificate}
    (h : parseServerCertificates s msg = .ok certs) :
    rawFields msg.body.items = (scan msg.body.items).map Prod.snd ∧
    4 + 5 * (rawFields msg.body.items).length +
      ((rawFields msg.body.items).map List.length).sum ≤ msg.body.items.length ∧
    ∀ raw ∈ rawFields msg.body.items, 0 < raw.length := by
  have checked := (scan_exact h).2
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
  obtain ⟨same,bound⟩ := raw_entries ran
  have eq : rawFields msg.body.items = (scan msg.body.items).map Prod.snd := by
    simp only [rawFields,scan,elim_ok hc,elim_ok hl,same]
  refine ⟨eq,?_,?_⟩
  · simp only [rawFields,elim_ok hc,elim_ok hl]
    rw [← body,← contents,List.length_append,show (Codec.encode ctx).length = 1 by rfl,
      Recorder.DrawSource.vec,show lengthFieldWidth (2^24-1) = 3 by decide +kernel]
    omega
  · rw [eq]
    intro raw mem
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp mem
    have dec := (checked row inRows).1
    apply List.length_pos_iff.mpr
    intro nil
    rw [nil,show Spec.X509.decode [] = none from rfl] at dec
    contradiction

private theorem original_field (c : Spec.X509.Certificate) (rows : List Row)
    (present : original c rows ≠ []) : original c rows ∈ rows.map Prod.snd := by
  induction rows with
  | nil => exact (present rfl).elim
  | cons row rows ih =>
    obtain ⟨d,raw⟩ := row
    rw [original] at present ⊢
    split at present
    · rename_i yes
      rw [ite_eq_left yes]
      exact List.mem_cons_self
    · rename_i no
      rw [ite_eq_right no]
      exact List.mem_cons_of_mem _ (ih present)

private theorem selected_member (ca : Authority) (epoch : Nat) (body : Bytes)
    (present : select ca epoch body ≠ []) :
    select ca epoch body ∈ (scan body).map Prod.snd := by
  unfold select at present ⊢
  dsimp only at present ⊢
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  simpa using original_field _ _ present

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {u : Ω} {body : Bytes} {key : Key}

private theorem source_parse (src : Source d plan q a z u body key) :
    ∃ s msg certs, msg.body.items = body ∧ parseServerCertificates s msg = .ok certs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,cap,_,eq,_⟩ := src
  obtain ⟨_,_,_,_,_,_,checked,_⟩ := cap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,accepted,_⟩ := checked
  obtain ⟨_,_,_,parsed,_,_⟩ := accepted
  exact ⟨_,_,_,eq,parsed⟩

public theorem source_size (env : Conditional.Environment d plan en q)
    (hw : d.law.support u) (src : Source d plan q a z u body key) :
    4 + 5 * (rawFields body).length + ((rawFields body).map List.length).sum ≤ 16384 ∧
      ∀ raw ∈ rawFields body, 0 < raw.length := by
  obtain ⟨_,_,_,rfl,parsed⟩ := source_parse src
  obtain ⟨_,bound,pos⟩ := raw_fields_exact parsed
  exact ⟨Nat.le_trans bound (src.new_edge env hw).1,pos⟩

public theorem source_fields (env : Conditional.Environment d plan en q)
    (hw : d.law.support u) (src : Source d plan q a z u body key) :
    select (en.book u) (d.publicInput u).epoch body ∈ rawFields body ∧
      (en.book u).Forgery (select (en.book u) (d.publicInput u).epoch body) := by
  obtain ⟨_,_,_,rfl,parsed⟩ := source_parse src
  have win := (src.new_edge env hw).2.2.1
  rw [(raw_fields_exact parsed).1]
  exact ⟨selected_member _ _ _ win.nonempty,win⟩

end TlsAuthentication.Foundations.Authority.Cut
