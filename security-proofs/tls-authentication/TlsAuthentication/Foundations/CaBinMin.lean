module

public import TlsAuthentication.Foundations.CaBinRaw
public import TlsAuthentication.Foundations.CaBinMinBer
import all TlsAuthentication.Foundations.CaBinMinBer
import all TlsAuthentication.Foundations.CaBinRaw
import all TlsAuthentication.Foundations.CaPathScan
import all Asn1
import all Ber
import all X509
import all Endian

/-! # Minimum size of a decoded certificate

Count only components required by the actual BER decoder. The issuer
and subject names may be empty, and the validity check may defer parsing
the time contents. Serial numbers, algorithm identifiers and BIT STRINGs
still require contents beyond the enclosing headers.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Spec.Asn1 Spec.X509

private theorem serial_min {t : Tlv} {v : Int} (h : int? t = some v) :
    1 ≤ t.contents.length := by
  apply List.length_pos_iff.mpr
  intro empty
  unfold int? primitive? at h
  rw [empty] at h
  split at h <;> contradiction

private theorem oid_min {t : Tlv} {v : List Nat} (h : oid? t = some v) :
    1 ≤ t.contents.length := by
  apply List.length_pos_iff.mpr
  intro empty
  unfold oid? primitive? at h
  rw [empty] at h
  split at h <;> contradiction

private theorem bit_min {t : Tlv} {v : BitString} (h : bitStringOfTlv? t = some v) :
    1 ≤ t.contents.length := by
  apply List.length_pos_iff.mpr
  intro empty
  obtain ⟨tc,con,n,bs⟩ := t
  change bs = [] at empty
  subst bs
  unfold bitStringOfTlv? berString? at h
  split at h
  · cases con <;> contradiction
  · contradiction

private theorem alg_min {t : Tlv} {a : AlgorithmIdentifier}
    (h : AlgorithmIdentifier.ofTlv? t = some a) : 3 ≤ t.contents.length := by
  unfold AlgorithmIdentifier.ofTlv? at h
  split at h
  · rename_i _ _ seq
    obtain ⟨_,id,_⟩ := Option.map_eq_some_iff.mp h
    have nonempty := oid_min id
    have len := sequence_size seq
    simp only [charge] at len
    omega
  · rename_i _ _ _ _ seq
    obtain ⟨_,id,_⟩ := Option.bind_eq_some_iff.mp h
    have nonempty := oid_min id
    have len := sequence_size seq
    simp only [charge] at len
    omega
  · contradiction

private theorem validity_min {t : Tlv} {v : Validity}
    (h : Validity.ofTlv? t = some v) : 4 ≤ t.contents.length := by
  unfold Validity.ofTlv? at h
  split at h
  · rename_i _ _ _ _ seq
    have len := sequence_size seq
    simp only [charge] at len
    omega
  · contradiction

private theorem spki_min {t : Tlv} {bs : Bytes} {v : SubjectPublicKeyInfo}
    (h : SubjectPublicKeyInfo.ofReceived? t bs = some v) : 8 ≤ t.contents.length := by
  unfold SubjectPublicKeyInfo.ofReceived? at h
  obtain ⟨_,parsed,_⟩ := Option.map_eq_some_iff.mp h
  unfold SubjectPublicKeyInfo.ofTlv? at parsed
  split at parsed
  · rename_i _ _ _ _ seq
    obtain ⟨_,alg,rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_,bits,_⟩ := Option.bind_eq_some_iff.mp rest
    have left := alg_min alg
    have right := bit_min bits
    have len := sequence_size seq
    simp only [charge] at len
    omega
  · contradiction

private theorem skip_charge (p : Tlv × Bytes → Bool) (xs : List (Tlv × Bytes)) :
    charge (optionalComponent p xs).2 ≤ charge xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    rw [optionalComponent]
    split
    · exact Nat.le_add_left _ _
    · exact Nat.le_refl _

private theorem tbs_min {t : Tlv} {v : TBSCertificate} (h : TBSCertificate.ofTlv? t = some v) :
    28 ≤ t.contents.length := by
  unfold TBSCertificate.ofTlv? at h
  obtain ⟨received,seq,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp rest
  have len := Nat.le_trans (skip_charge (isTagged 0 ·.1) received) (sequence_size seq)
  split at ok
  · rename_i components
    unfold optionalComponent at len
    rw [components] at len
    simp only [charge] at len
    dsimp only at ok
    split at ok
    · obtain ⟨_,serial,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,alg,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,dates,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,spki,_⟩ := Option.bind_eq_some_iff.mp rest
      have a := serial_min serial
      have b := alg_min alg
      have c := validity_min dates
      have d := spki_min spki
      omega
    · contradiction
  · contradiction

private theorem cert_min {t : Tlv} {c : Certificate} (h : Certificate.ofTlv? t = some c) :
    38 ≤ t.contents.length := by
  unfold Certificate.ofTlv? at h
  split at h
  · rename_i _ _ _ _ _ _ seq
    obtain ⟨_,inner,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,alg,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,bits,_⟩ := Option.bind_eq_some_iff.mp rest
    have len := sequence_size seq
    simp only [charge] at len
    have a := tbs_min inner
    have b := alg_min alg
    have c := bit_min bits
    omega
  · contradiction

public theorem decode_minimum {raw : Bytes} {c : Certificate}
    (h : Spec.X509.decode raw = some c) : 40 ≤ raw.length := by
  unfold Spec.X509.decode at h
  split at h
  · rename_i _ pre
    unfold decodePrefix at pre
    obtain ⟨⟨_,_⟩,read,rest⟩ := Option.bind_eq_some_iff.mp pre
    obtain ⟨_,parsed,_⟩ := Option.bind_eq_some_iff.mp rest
    have inner := cert_min parsed
    have outer := ber_size read
    omega
  · contradiction

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {u : Ω} {body : Bytes} {key : Key}

public theorem source_minimum (_env : Conditional.Environment d plan en q)
    (_hw : d.law.support u) (src : Source d plan q a z u body key) :
    ∀ raw ∈ rawFields body, 40 ≤ raw.length := by
  obtain ⟨_,_,_,rfl,parsed⟩ := source_parse src
  rw [(raw_fields_exact parsed).1]
  intro raw mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact decode_minimum ((scan_exact parsed).2 p hp).1

public theorem source_count (env : Conditional.Environment d plan en q)
    (hw : d.law.support u) (src : Source d plan q a z u body key) :
    (rawFields body).length ≤ 364 := by
  have sum (fields : List Bytes) (minLen : ∀ raw ∈ fields, 40 ≤ raw.length) :
      40 * fields.length ≤ (fields.map List.length).sum := by
    induction fields with
    | nil => exact Nat.le_refl _
    | cons raw fields ih =>
      have head := minLen raw List.mem_cons_self
      have rest := ih (fun r hr => minLen r (List.mem_cons_of_mem _ hr))
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have small := (source_size env hw src).1
  have bytes := sum _ (source_minimum env hw src)
  omega

end TlsAuthentication.Foundations.Authority.Cut
