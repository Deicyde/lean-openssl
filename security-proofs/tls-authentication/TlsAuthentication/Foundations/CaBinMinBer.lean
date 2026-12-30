module

public import TlsAuthentication.Foundations.ReadAliasBer
import all TlsAuthentication.Foundations.ReadAliasHeader
import all TlsAuthentication.Foundations.ReadAliasBer
import all Asn1
import all Ber

/-! # Lower bounds on the sizes of received BER components

Count at least one tag octet and one length octet in each successful
read. For an indefinite length, the recovery lemma retains the contents
and discards the end-of-contents marker. No DER premise is required.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Spec.Asn1

private theorem recovered_length {raw : List UInt8} {x : Tlv}
    (h : BerPrefix.recover raw = some x) : 2 + x.contents.length ≤ raw.length := by
  unfold BerPrefix.recover at h
  obtain ⟨⟨tc,con,n,len,tail⟩,header,result⟩ := Option.bind_eq_some_iff.mp h
  unfold readBerHeader at header
  obtain ⟨⟨_,_,_,more⟩,reader,next⟩ := Option.bind_eq_some_iff.mp header
  obtain ⟨⟨_,_⟩,width,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  obtain ⟨tag,beginning,unchanged⟩ := BerPrefix.identifier reader
  obtain ⟨pre,consumed,again⟩ := BerPrefix.length_field width
  have tagPos : 0 < tag.length := List.length_pos_iff.mpr fun empty => by
    have impossible := unchanged []
    rw [empty] at impossible
    contradiction
  have prePos : 0 < pre.length := List.length_pos_iff.mpr fun empty => by
    have impossible := again []
    rw [empty] at impossible
    contradiction
  cases result
  rw [beginning,consumed,List.length_append,List.length_append]
  split <;> simp only [List.length_take] <;> omega

public theorem ber_size {bs rest : List UInt8} {x : Tlv}
    (h : readBer bs = some (x,rest)) :
    2 + x.contents.length + rest.length ≤ bs.length := by
  obtain ⟨pre,eq,read⟩ := BerPrefix.read_with h
  rw [eq,List.length_append]
  exact Nat.add_le_add_right (recovered_length read) _

private def charge : List (Tlv × List UInt8) → Nat
  | [] => 0
  | (x,_) :: rest => 2 + x.contents.length + charge rest

private theorem component_size {fuel : Nat} {bs : List UInt8} {xs : List (Tlv × List UInt8)}
    (h : elementsWith.go readBer fuel bs = some xs) : charge xs ≤ bs.length := by
  induction fuel generalizing bs xs with
  | zero =>
    cases bs <;> rw [elementsWith.go] at h <;> cases h
    exact Nat.le_refl _
  | succ fuel ih =>
    cases bs with
    | nil =>
      rw [elementsWith.go] at h
      cases h
      exact Nat.le_refl _
    | cons b bs =>
      rw [elementsWith.go] at h
      case x_2 => simp
      split at h
      · rename_i t rest read
        obtain ⟨ys,more,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [charge]
        exact Nat.le_trans (Nat.add_le_add_left (ih more) _) (ber_size read)
      · contradiction

private theorem sequence_size {t : Tlv} {xs : List (Tlv × List UInt8)}
    (h : berSequence? t = some xs) : charge xs ≤ t.contents.length := by
  unfold berSequence? at h
  split at h
  · exact component_size h
  · contradiction

end TlsAuthentication.Foundations.Authority.Cut
