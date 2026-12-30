module

public import TlsAuthentication.Foundations.SignLocateKey
public import TlsAuthentication.Foundations.PathIndex
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Certificate
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all Endian

/-!
# The first encoded certificate in a supported flight

The context is empty. The three-byte list length follows it, so the
first CertificateEntry starts at byte four. The leaf retains the exact
received encoding, including any encoding choices accepted by the decoder.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Online Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Authority (candidateAt)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {q : Resources} {a : d.Attacker} {z : Advice d}

@[expose] public noncomputable def leaf (v : Supported d plan q a z) : Bytes :=
  candidateAt (stream v).certificate.body.items 4

private theorem beThree (w : Nat) (hw : w = 3) (n : Nat) (hn : n < 256^3) :
    Spec.Endian.beFixedBytes w ⟨n % UInt8.size^w,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      [UInt8.ofNat (n/65536),UInt8.ofNat (n/256),UInt8.ofNat n] := by
  subst w
  have octet (k : Nat) : UInt8.ofNat (k % 256) = UInt8.ofNat k := UInt8.ofNat_mod_size
  simp only [Spec.Endian.beFixedBytes,Spec.Endian.leFixedBytes,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append,UInt8.size,Nat.mod_eq_of_lt hn,octet,
    Nat.div_div_eq_div_mul]

private theorem encode24 {lo : Nat} (v : Vec UInt8 lo (2^24-1)) :
    Codec.encode v = [UInt8.ofNat (v.items.length/65536),UInt8.ofNat (v.items.length/256),
      UInt8.ofNat v.items.length] ++ v.items := by
  have items : v.contents = v.items := List.flatMap_singleton' v.items
  have le : v.contents.length ≤ 2^24 - 1 := v.le_ceiling
  change v.encode = _
  rw [Vec.encode,beThree _ (by decide +kernel) _ (by omega),items]

private theorem first_field {sent : List ExtensionType} {fuel : Nat}
    {bs : Bytes} {cert : Spec.X509.Certificate} {others : List Spec.X509.Certificate}
    (h : certificateEntries sent fuel bs = .ok (cert :: others)) :
    ∃ (field : Vec UInt8 0 (2^24-1)) (tail : Bytes),
      bs = Codec.encode field ++ tail ∧ Spec.X509.decode field.items = some cert := by
  cases bs with
  | nil => rw [certificateEntries] at h; cases h
  | cons b bs =>
    cases fuel with
    | zero => rw [certificateEntries] at h; cases h
    | succ n =>
      rw [certificateEntries] at h
      case x_2 => simp
      obtain ⟨⟨field,tail⟩,parsed,h⟩ := bind_ok h
      obtain ⟨c,hc,h⟩ := bind_ok h
      obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok h
      repeat obtain ⟨_,_,h⟩ := bind_ok h
      cases h
      unfold decodeField at parsed
      exact ⟨field,tail,((LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok parsed)).symm,
        der_ok hc⟩

private theorem parsed_leaf (v : Supported d plan q a z) :
    ∃ s cert others, parseServerCertificates s (stream v).certificate.toHandshake =
      .ok (cert :: others) := by
  obtain ⟨_,_,x,run,_,_,last,t,b,w,cap,_⟩ := v.property.2
  have checks := cap.2.2.2.2.2.2.1
  have same := (Recorder.same_messages cap.2.2.2.2.1 checks).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,accepted,_⟩ := checks
  obtain ⟨cert,others,_,parsed,_,_⟩ := accepted
  rw [stream_eq v run cap,← same]
  exact ⟨_,cert,others,parsed⟩

private theorem layout (v : Supported d plan q a z) :
    ∃ (list : Vec UInt8 1 (2^24-1)) (field : Vec UInt8 0 (2^24-1)) (tail : Bytes),
      (stream v).certificate.body.items = 0 :: Codec.encode list ∧
      list.items = Codec.encode field ++ tail ∧ leaf v = field.items ∧
      (Spec.X509.decode field.items).bind (fun c =>
        Spec.Keys.publicKey c.tbsCertificate.subjectPublicKeyInfo) = streamKey (stream v) := by
  obtain ⟨s,cert,others,h⟩ := parsed_leaf v
  have scan := (Authority.Cut.scan_exact h).1
  unfold parseServerCertificates readCertificateEntries at h
  obtain ⟨⟨ctx,rest⟩,hc,h⟩ := bind_ok h
  obtain ⟨_,chk,h⟩ := bind_ok h
  obtain ⟨list,hl,entries⟩ := bind_ok h
  obtain ⟨field,tail,first,dec⟩ := first_field entries
  have zero : ctx = 0 := by
    unfold check at chk
    split at chk
    · exact beq_iff_eq.mp (by assumption)
    · cases chk
  unfold decodeField at hc
  unfold decodeWhole at hl
  have body : Codec.encode ctx ++ rest = (stream v).certificate.body.items :=
    (LawfulCodec.decode_eq_some_iff _ _ _).mp (elim_ok hc)
  have contents : Codec.encode list = rest :=
    (LawfulCodec.decodeExact_eq_some_iff _ _).mp (elim_ok hl)
  have shape : (stream v).certificate.body.items = 0 :: Codec.encode list := by
    rw [← body,zero,contents]
    rfl
  refine ⟨list,field,tail,shape,first,?_,?_⟩
  · have read : Codec.decode list.items = some (field,tail) :=
      (LawfulCodec.decode_eq_some_iff _ _ _).mpr first.symm
    rw [leaf,candidateAt,shape,encode24]
    change (match Codec.decode (α := Vec UInt8 0 (2^24-1)) list.items with
      | some (a,_) => a.items
      | none => []) = _
    rw [read]
  rw [dec,streamKey,bodyKey,scan]
  rfl

public theorem leaf_bytes (v : Supported d plan q a z) :
    ∃ tail : Bytes, (stream v).certificate.body.items =
      [0, UInt8.ofNat (((stream v).certificate.body.items.length-4)/65536),
        UInt8.ofNat (((stream v).certificate.body.items.length-4)/256),
        UInt8.ofNat ((stream v).certificate.body.items.length-4),
        UInt8.ofNat ((leaf v).length/65536), UInt8.ofNat ((leaf v).length/256),
        UInt8.ofNat (leaf v).length] ++ leaf v ++ tail := by
  obtain ⟨list,field,tail,body,first,eq,_⟩ := layout v
  have size : (stream v).certificate.body.items.length - 4 = list.items.length := by
    rw [body,encode24,List.length_cons,List.length_append]
    change 3 + list.items.length + 1 - 4 = _
    omega
  refine ⟨tail,?_⟩
  rw [size,body,encode24,eq,first,encode24]
  simp only [List.cons_append,List.nil_append]

public theorem leaf_bound (v : Supported d plan q a z) : (leaf v).length < 2^24 := by
  obtain ⟨_,field,_,_,_,eq,_⟩ := layout v
  have le := field.le_ceiling
  rw [show field.items.flatMap Codec.encode = field.items from List.flatMap_singleton' _] at le
  rw [eq]
  omega

public theorem leaf_key (v : Supported d plan q a z) :
    (Spec.X509.decode (leaf v)).bind (fun c =>
      Spec.Keys.publicKey c.tbsCertificate.subjectPublicKeyInfo) = streamKey (stream v) := by
  obtain ⟨_,_,_,_,_,eq,key⟩ := layout v
  rw [eq,key]

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
