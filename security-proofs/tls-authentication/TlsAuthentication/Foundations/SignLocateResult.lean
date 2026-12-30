module

public import TlsAuthentication.Foundations.SignLocateAddress
public import TlsAuthentication.Foundations.SignLocateFinished
public import TlsAuthentication.Foundations.SignLocateLength
public import TlsAuthentication.Foundations.SignLocateFullPrice
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit

/-! # Computing the terminal scheme, signature and digest width -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

open Authority.Packet.Fragments (fee)

@[expose] public noncomputable def isWide (u : Supported d plan q a z) :=
  (needed a.val.length u).left.length == 146

/-- A single additional read of the Finished header selects the width.
The end position includes the four handshake and four signature header bytes. -/
public theorem finished_read (env : Conditional.Environment d plan en q)
    (material : Material row src)
    (sum : Available src 26 (fun u => offset (row u) + (needed a.val.length (row u)).right.length)) :
    Simple src [wide (needed a.val.length ∘ row)] 27 := by
  intro bit mem
  cases List.mem_singleton.mp mem
  exact probe_byte material sum (fun u => signature_length_bound env (row u)) (·+11)
    ⟨4,by decide⟩ (fun u _ => finished_flag env (row u))

public theorem locate_cost :
    6200000000 + (12 * gatesFor 27 + 9*26) + gatesFor 27 ≤ 11000000000 := by
  decide +kernel

@[expose] public def Located (row : A → Supported d plan q a z) (src : A → Bits) :=
  Material row src ∧ Available src 26 (offset ∘ row) ∧
    (∃ j, ∀ u, wire (src u) j = isWide (row u)) ∧
    Available src 25 (pairLength ∘ row) ∧
    ∃ pin, ∀ u, wire (src u) pin = isReq (row u)

public theorem locate_result (env : Conditional.Environment d plan en q)
    (material : Material row (fun u => gates (input u) base)) :
    ∃ tail : Code, tail.length ≤ 11000000000 ∧
      Located row (fun u => gates (input u) (base ++ tail)) := by
  obtain ⟨a1,n1,addr,pair,pin,hp⟩ := locate_with_headers env material
  obtain ⟨a2,n2,pos⟩ := signature_length env (keep_bytes material a1) addr
  have bytes := keep_bytes (keep_bytes material a1) a2
  obtain ⟨a3,n3,flag⟩ := compute_suffix (input := input) _ (finished_read env bytes pos)
  rw [List.length_singleton,Nat.mul_one] at n3
  obtain ⟨j,hj⟩ := flag _ List.mem_cons_self
  refine ⟨a1 ++ a2 ++ a3,?_,?_⟩
  · rw [List.length_append,List.length_append]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add n1 n2) n3) locate_cost
  rw [← List.append_assoc,← List.append_assoc]
  exact ⟨keep_bytes bytes a3,keep_word (keep_word addr a2) a3,⟨j,fun u => hj u trivial⟩,
    keep_word (keep_word pair a2) a3,a3.length+(a2.length+pin),fun u =>
      (keep_wire _ _ _ _ _).trans ((keep_wire _ _ _ _ _).trans (hp u))⟩

public theorem locate_priced (env : Conditional.Environment d plan en q)
    (width : ∀ u, (input u).length ≤ 2^40 * 2^40) (paid : fee base ≤ 677*2^40)
    (material : Material row (fun u => gates (input u) base)) :
    ∃ rest : Code, fee (base ++ rest) ≤ 681*2^40 ∧
      Located row (fun u => gates (input u) (base ++ rest)) := by
  obtain ⟨tail,len,out⟩ := locate_result env material
  obtain ⟨rest,_,cost,same⟩ := clean_priced_long width paid len
  refine ⟨rest,cost,?_⟩
  rw [show (fun u => gates (input u) (base ++ rest)) =
    (fun u => gates (input u) (base ++ tail)) from funext same]
  exact out

public theorem Located.read (env : Conditional.Environment d plan en q) (h : Located row src) :
    Simple src (digits 3 (fun u => (needed a.val.length (row u)).tag)) 29 ∧
    Simple src [wide (needed a.val.length ∘ row)] 29 ∧
    Simple src (right 2048 (needed a.val.length ∘ row)) 29 := by
  obtain ⟨mat,addr,⟨i,hi⟩,_⟩ := h
  refine ⟨simple_tag env mat (address_word addr) (by decide),?_,
    simple_right env mat (address_word addr) (by decide)⟩
  intro f mem
  cases List.mem_singleton.mp mem
  exact read_bit i (by decide) (fun u _ => hi u)

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
