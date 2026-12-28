module

public import Ber
import all Ber
import all Asn1
import all Endian

/-!
# The accepted BER header determines its own boundary

The parser accepts nonminimal long tags and long lengths. Use its actual
tag and length rules, retaining the exact prefix on which they succeeded.
-/

namespace TlsAuthentication.Foundations.Authority.BerPrefix
open Spec.Asn1 Spec.Endian

private abbrev Octets := List UInt8

private theorem leading {p : UInt8 → Bool} {bs : Octets} {last : UInt8} {rest : Octets}
    (head : bs.drop (bs.takeWhile p).length = last :: rest) :
    bs = bs.takeWhile p ++ last :: rest ∧
      ∀ after, (bs.takeWhile p ++ last :: after).takeWhile p = bs.takeWhile p := by
  induction bs with
  | nil => simp at head
  | cons b bs ih =>
    cases hb : p b with
    | false =>
      simp only [List.takeWhile_cons, hb, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.drop_zero] at head
      cases head
      simp [hb]
    | true =>
      simp only [List.takeWhile_cons, hb, ↓reduceIte, List.length_cons, List.drop_succ_cons] at head
      obtain ⟨eq, rest⟩ := ih head
      constructor
      · simpa [hb] using eq
      · intro after
        simp only [List.takeWhile_cons, hb, ↓reduceIte, List.cons_append, rest]

private theorem tag_number {bs rest : Octets} {n : Nat}
    (h : readTagNumber bs = some (n,rest)) :
    ∃ pre, bs = pre ++ rest ∧ ∀ after, readTagNumber (pre ++ after) = some (n,after) := by
  unfold readTagNumber at h
  dsimp only at h
  split at h
  · rename_i last after head
    obtain ⟨prefixEq, unchanged⟩ := leading head
    split at h
    · rename_i ok
      cases h
      refine ⟨bs.takeWhile (2 ^ 7 ≤ ·.toNat) ++ [last], ?_, ?_⟩
      · simpa only [List.append_assoc,List.singleton_append] using prefixEq
      · intro tail
        unfold readTagNumber
        dsimp only
        rw [List.append_assoc, List.singleton_append, unchanged, List.drop_left]
        exact ite_eq_left ok
    · contradiction
  · contradiction

private theorem identifier {bs rest : Octets} {tc : TagClass} {con : Bool} {n : Nat}
    (h : readBerIdentifier bs = some (tc,con,n,rest)) :
    ∃ pre, bs = pre ++ rest ∧
      ∀ after, readBerIdentifier (pre ++ after) = some (tc,con,n,after) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    rw [readBerIdentifier] at h
    dsimp only at h
    split at h
    · rename_i low
      cases h
      exact ⟨[b], rfl, fun after => by rw [List.singleton_append, readBerIdentifier]; exact ite_eq_left low⟩
    · rename_i high
      obtain ⟨⟨x,more⟩, parsed, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      obtain ⟨pre, used, ok⟩ := tag_number parsed
      refine ⟨b :: pre, by rw [used]; rfl, fun after => ?_⟩
      rw [List.cons_append,readBerIdentifier]
      dsimp only
      rw [ite_eq_right high,ok]
      rfl

private theorem length_field {bs rest : Octets} {n : Option Nat}
    (h : readBerLength bs = some (n,rest)) :
    ∃ pre, bs = pre ++ rest ∧ ∀ after, readBerLength (pre ++ after) = some (n,after) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    rw [readBerLength] at h
    dsimp only at h
    split at h
    · rename_i short
      cases h
      exact ⟨[b],rfl, fun after => by rw [List.singleton_append,readBerLength,ite_eq_left short]⟩
    rename_i long
    split at h
    · rename_i indefinite
      cases h
      exact ⟨[b],rfl,fun after => by
        rw [List.singleton_append,readBerLength,ite_eq_right long,ite_eq_left indefinite]⟩
    rename_i definite
    split at h
    · rename_i enough
      cases h
      let count := b.toNat - 2^7
      let head := bs.take count
      have len : head.length = count := by
        rw [show head = bs.take count from rfl,List.length_take,Nat.min_eq_left enough]
      refine ⟨b :: head, ?_, fun after => ?_⟩
      · simp [head,count]
      rw [List.cons_append,readBerLength,ite_eq_right long,ite_eq_right definite]
      dsimp only
      have fits : count ≤ (head ++ after).length := by rw [List.length_append,len]; omega
      rw [ite_eq_left fits]
      have first : (head ++ after).take count = head := by rw [← len, List.take_left]
      have tail : (head ++ after).drop count = after := by rw [← len, List.drop_left]
      rw [first,tail]
    · contradiction

private theorem header {bs more tail : Octets} {tc : TagClass} {con : Bool} {n : Nat}
    {len : Option Nat}
    (id : readBerIdentifier bs = some (tc,con,n,more))
    (width : readBerLength more = some (len,tail)) :
    ∃ pre, bs = pre ++ tail ∧
      ∀ after, readBerHeader (pre ++ after) = some (tc,con,n,len,after) := by
  obtain ⟨a,eq₁,ha⟩ := identifier id
  obtain ⟨b,eq₂,hb⟩ := length_field width
  exact ⟨a ++ b,by rw [eq₁,eq₂,List.append_assoc], fun after => by
    rw [List.append_assoc,readBerHeader,ha]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [hb]
    rfl⟩

end TlsAuthentication.Foundations.Authority.BerPrefix
