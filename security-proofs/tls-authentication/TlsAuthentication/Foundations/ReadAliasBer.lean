module

public import TlsAuthentication.Foundations.ReadAliasHeader
import all TlsAuthentication.Foundations.ReadAliasHeader
import all Ber
import all Asn1

/-!
# A successful BER read is determined by the octets it consumed

In the indefinite form, the final two octets are the end-of-contents
marker. The contents include the complete original encodings of the
children, including any nested end-of-contents markers.
-/

namespace TlsAuthentication.Foundations.Authority.BerPrefix
open Spec.Asn1

private theorem until_tail {reader : Octets → Option (Tlv × Octets)}
    (consumes : ∀ bs x tail, reader bs = some (x,tail) → ∃ pre, bs = pre ++ tail)
    {steps : Nat} {bs contents after : Octets}
    (h : untilEndOfContents reader steps bs = some (contents,after)) :
    bs = contents ++ [0,0] ++ after := by
  induction steps generalizing bs contents with
  | zero =>
    by_cases eoc : ∃ z, bs = 0 :: 0 :: z
    · obtain ⟨z,rfl⟩ := eoc
      rw [untilEndOfContents] at h
      cases h
      rfl
    rw [untilEndOfContents] at h
    · contradiction
    · exact fun z eq => eoc ⟨z,eq⟩
  | succ steps ih =>
    by_cases eoc : ∃ z, bs = 0 :: 0 :: z
    · obtain ⟨z,rfl⟩ := eoc
      rw [untilEndOfContents] at h
      cases h
      rfl
    rw [untilEndOfContents] at h
    · obtain ⟨⟨x,tail⟩, read, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨inner,rest⟩, children, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨pre, rfl⟩ := consumes _ _ _ read
      have eq := ih children
      simp only [List.length_append, Nat.add_sub_cancel, List.take_left, List.append_assoc,eq]
    · exact fun z eq => eoc ⟨z,eq⟩

/-- Interpret the exact octets of one already-accepted TLV. Recovery does
not depend on the enclosing buffer's length or on recursion fuel. -/
private def recover (bs : Octets) : Option Tlv := do
  let (tc,con,n,len,tail) ← readBerHeader bs
  let value := match len with
    | some _ => tail
    | none => tail.take (tail.length - 2)
  return ⟨tc,con,n,value⟩

private theorem read_with {depth : Nat} {bs rest : Octets} {x : Tlv}
    (h : readBerWith depth bs = some (x,rest)) :
    ∃ pre, bs = pre ++ rest ∧ recover pre = some x := by
  induction depth generalizing bs x rest with
  | zero => contradiction
  | succ depth ih =>
    rw [readBerWith] at h
    split at h
    · contradiction
    obtain ⟨⟨tc,con,n,more⟩, id, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨len,tail⟩, width, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pre, eq, head⟩ := header id width
    cases len with
    | some size =>
      dsimp only at h
      split at h
      · cases h
        refine ⟨pre ++ tail.take size, ?_, ?_⟩
        · rw [eq,List.append_assoc,List.take_append_drop]
        · rw [recover,head]; rfl
      · contradiction
    | none =>
      dsimp only at h
      split at h
      · obtain ⟨⟨contents, after⟩, children, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        have body := until_tail (fun _ _ _ read => by
          obtain ⟨used, e, _⟩ := ih read
          exact ⟨used,e⟩) children
        refine ⟨pre ++ (contents ++ [0,0]), ?_, ?_⟩
        · simp only [eq,body,List.append_assoc]
        · rw [recover,head]
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [List.length_append, show ([0,0] : Octets).length = 2 from rfl, Nat.add_sub_cancel,
            List.take_left]
          rfl
      · contradiction

private theorem recover_of_read {bs rest : Octets} {x : Tlv} (h : readBer bs = some (x,rest)) :
    recover (bs.take (bs.length - rest.length)) = some x := by
  obtain ⟨pre, eq, ok⟩ := read_with h
  rw [eq,List.length_append,Nat.add_sub_cancel,List.take_left]
  exact ok

/-- Two successful reads agree on the TLV if the original consumed bytes
agree. Bytes following the TLV and BER recursion depths may differ. -/
public theorem equal_of_consumed {bs rest bs' rest' : List UInt8} {x y : Tlv}
    (a : readBer bs = some (x,rest)) (b : readBer bs' = some (y,rest'))
    (same : bs.take (bs.length - rest.length) = bs'.take (bs'.length - rest'.length)) :
    x = y := by
  have first := recover_of_read a
  rw [same] at first
  exact Option.some.inj (first.symm.trans (recover_of_read b))

end TlsAuthentication.Foundations.Authority.BerPrefix
