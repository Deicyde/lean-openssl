module

public import TlsAuthentication.Foundations.SignLocateResult
import all TlsAuthentication.Foundations.SignBitsFields

/-!
# Computing the start of the Certificate frame

The request flag selects one or two preceding bodies and their respective
header counts. The same gate sequence covers both possible paths.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {input : A → Bits} {base : Code}

private noncomputable def bodies (u : Supported d plan q a z) : Nat :=
  if isReq u then pairLength u else extLen u

private noncomputable def headers (u : Supported d plan q a z) : Nat :=
  if isReq u then 8 else 4

private theorem total (u : Supported d plan q a z) : front u = bodies u + headers u := by
  cases h : isReq u with
  | true => rw [front_next u h,bodies,headers,ite_eq_left h,ite_eq_left h,pairLength]
  | false => simp only [front_eq,req_absent u h,Nat.add_zero,bodies,headers,h,
      Bool.false_eq_true,↓reduceIte]

private theorem front_reads (seen : Located row (fun u => gates (input u) base)) :
    Simple (fun u => gates (input u) base)
      (digits 26 (bodies ∘ row) ++ digits 26 (headers ∘ row)) 2 := by
  obtain ⟨mat,_,_,pair,pin,tag⟩ := seen
  have first := widen_word (first_length mat) (fun u => ext_bound (row u)) 26
  have both := widen_word pair (fun u => pair_bound (row u)) 26
  intro bit mem
  rcases List.mem_append.mp mem with len | frame
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp len
    refine ⟨pin,?_⟩
    intro req
    cases req with
    | false =>
      obtain ⟨k,read⟩ := first j
      refine read_bit k (by decide) ?_
      intro u hu
      have no := (tag u).symm.trans hu.2
      change wire (gates (input u) base) k = (bodies (row u)).testBit j.val
      simp only [bodies,no,Bool.false_eq_true,↓reduceIte]
      exact read u
    | true =>
      obtain ⟨k,read⟩ := both j
      refine read_bit k (by decide) ?_
      intro u hu
      change wire (gates (input u) base) k = (bodies (row u)).testBit j.val
      rw [bodies,ite_eq_left ((tag u).symm.trans hu.2)]
      exact read u
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp frame
  refine ⟨pin,fun req => constant_bit ((if req then 8 else 4 : Nat).testBit j.val) ?_⟩
  intro u hu
  change (headers (row u)).testBit j.val = _
  rw [headers,(tag u).symm.trans hu.2]

public theorem locate_front (seen : Located row (fun u => gates (input u) base)) :
    ∃ tail : Code, tail.length ≤ 1000 ∧
      Available (fun u => gates (input u) (base ++ tail)) 26 (front ∘ row) := by
  obtain ⟨sel,cost,out⟩ := compute_suffix (input := input) base (front_reads seen)
  simp only [List.length_append,digits,List.length_ofFn] at cost
  have lengths : Available (fun u => gates (input u) (base ++ sel)) 26 (bodies ∘ row) :=
    BitsTest.read_digits (fun _ mem => out _ (List.mem_append_left _ mem))
  have framing : Available (fun u => gates (input u) (base ++ sel)) 26 (headers ∘ row) :=
    BitsTest.read_digits (fun _ mem => out _ (List.mem_append_right _ mem))
  obtain ⟨adder,len,sum⟩ := add_word_nine lengths framing
  refine ⟨sel ++ adder,?_,?_⟩
  · rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add cost len) (by decide)
  rw [← List.append_assoc]
  intro j
  obtain ⟨pin,read⟩ := sum j
  refine ⟨pin,fun u => ?_⟩
  rw [Function.comp_apply,total]
  exact read u

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
