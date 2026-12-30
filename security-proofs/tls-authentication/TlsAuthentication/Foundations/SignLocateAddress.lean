module

public import TlsAuthentication.Foundations.SignLocateThird
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit

/-! # An address circuit for every captured CertificateVerify -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

private theorem offset_add {pin : Nat}
    (tag : ∀ u, wire (gates (input u) base) pin = isReq (row u))
    (pair : Available (fun u => gates (input u) base) 25 (pairLength ∘ row))
    (third : BitsTest.Visible (fun u => gates (input u) base) (certBits row)) :
    ∃ more : Code, more.length ≤ gatesFor 2 * 52 + 2 * (9*26) ∧
      Available (fun u => gates (input u) (base ++ more)) 26 (offset ∘ row) := by
  obtain ⟨sel,cost,out⟩ := compute_suffix (input := input) base (extra_reads tag third)
  simp only [List.length_append,digits,List.length_ofFn] at cost
  have extra : Available (fun u => gates (input u) (base ++ sel)) 26 (extraBody ∘ row) :=
    BitsTest.read_digits (fun _ mem => out _ (List.mem_append_left _ mem))
  have headers : Available (fun u => gates (input u) (base ++ sel)) 26 (framingBytes ∘ row) :=
    BitsTest.read_digits (fun _ mem => out _ (List.mem_append_right _ mem))
  have n := keep_word (widen_word pair (fun u => pair_bound (row u)) 26) sel
  obtain ⟨first,len1,partialSum⟩ := add_word_nine n extra
  obtain ⟨second,len2,total⟩ := add_word_nine partialSum (keep_word headers first)
  refine ⟨sel ++ first ++ second,?_,?_⟩
  · rw [List.length_append,List.length_append]
    omega
  rw [← List.append_assoc,← List.append_assoc]
  intro j
  obtain ⟨p,hp⟩ := total j
  refine ⟨p,fun u => ?_⟩
  rw [Function.comp_apply,offset_total]
  exact hp u

public theorem offset_gates :
    25*gatesFor 25 + 9*25 + gatesFor 26 * 24 + (gatesFor 2 * 52 + 2*(9*26)) ≤
      6200000000 := by
  decide +kernel

/-- The same fixed code works on every row. The first two body lengths
select a third length field when a request was present. Two final adds
include the third body if needed and account for all framing bytes. -/
public theorem locate_with_headers (env : Conditional.Environment d plan en q)
    (material : Material row (fun u => gates (input u) base)) :
    ∃ tail : Code, tail.length ≤ 6200000000 ∧
      Available (fun u => gates (input u) (base ++ tail)) 26 (offset ∘ row) ∧
      Available (fun u => gates (input u) (base ++ tail)) 25 (pairLength ∘ row) ∧
      ∃ pin, ∀ u, wire (gates (input u) (base ++ tail)) pin = isReq (row u) := by
  obtain ⟨part,tag,fee,flag,word⟩ := locate_pair env material
  obtain ⟨read,len,third⟩ := compute_suffix (input := input) (base ++ part)
    (third_reads (keep_bytes material part) word)
  rw [certBits,List.length_ofFn] at len
  have retained (u : A) :
      wire (gates (input u) ((base ++ part) ++ read)) (read.length+tag) = isReq (row u) :=
    (keep_wire _ _ _ _ _).trans (flag u)
  obtain ⟨last,cost,all⟩ := offset_add retained (keep_word word read) third
  refine ⟨part ++ read ++ last,?_,?_⟩
  · rw [List.length_append,List.length_append]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add fee len) cost) offset_gates
  rw [← List.append_assoc,← List.append_assoc]
  exact ⟨all,keep_word (keep_word word read) last,last.length+(read.length+tag),
    fun u => (keep_wire _ _ _ _ _).trans (retained u)⟩

public theorem locate_offset (env : Conditional.Environment d plan en q)
    (material : Material row (fun u => gates (input u) base)) :
    ∃ tail : Code, tail.length ≤ 6200000000 ∧
      Available (fun u => gates (input u) (base ++ tail)) 26 (offset ∘ row) := by
  obtain ⟨code,len,pos,_⟩ := locate_with_headers env material
  exact ⟨code,len,pos⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
