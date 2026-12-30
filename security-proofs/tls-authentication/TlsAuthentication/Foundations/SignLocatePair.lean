module

public import TlsAuthentication.Foundations.SignLocateWire
public import TlsAuthentication.Foundations.SignLocateFrames
public import TlsAuthentication.Foundations.SignLocateAdd
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit

/-! # Locating the next header without assuming a fixed length -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

/-- Every flight starts with EncryptedExtensions. The second frame is
either CertificateRequest or Certificate. Both have a 24-bit length. -/
public theorem first_length (mat : Material row src) : Available src 24 (extLen ∘ row) := by
  intro j
  obtain ⟨pin,eq⟩ := mat (position j.val) ⟨j.val%8,by omega⟩
  refine ⟨pin,fun u => ?_⟩
  have header := ext_header (row u) j
  exact (eq u header.1).trans header.2

@[expose] public noncomputable def requestBit (row : A → Supported d plan q a z) : Bit A :=
  ⟨fun _ => True,isReq ∘ row⟩

public theorem next_reads (env : Conditional.Environment d plan en q)
    (mat : Material row src) :
    Simple src (requestBit row :: digits 24 (nextLen ∘ row)) 25 := by
  intro f hf
  have addr := first_length mat
  have size (u : A) : (extLen ∘ row) u < 2^24 := ext_bound _
  rcases List.mem_cons.mp hf with rfl | digit
  · exact probe_byte mat addr size (·+4) ⟨2,by decide⟩ (fun u _ => req_tag env (row u))
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp digit
  exact probe_byte mat addr size (fun p => p+4+position j.val)
    ⟨j.val%8,by omega⟩ (fun u _ => next_header (row u) j)

/-- Both data lengths together fit 25 bits. Keep the eight bytes of
framing separate so this also works at the maximum possible lengths. -/
@[expose] public noncomputable def pairLength (u : Supported d plan q a z) :=
  extLen u + nextLen u

public theorem pair_bound (u : Supported d plan q a z) : pairLength u < 2^25 := by
  have := ext_bound u
  have := next_bound u
  unfold pairLength
  omega

public theorem locate_pair (env : Conditional.Environment d plan en q)
    (mat : Material row (fun u => gates (input u) base)) :
    ∃ (tail : Code) (tag : Nat), tail.length ≤ 25 * gatesFor 25 + 9*25 ∧
      (∀ u, wire (gates (input u) (base ++ tail)) tag = isReq (row u)) ∧
      Available (fun u => gates (input u) (base ++ tail)) 25 (pairLength ∘ row) := by
  obtain ⟨code,len,out⟩ := compute_suffix (input := input) base (next_reads env mat)
  rw [List.length_cons,digits,List.length_ofFn,Nat.mul_comm] at len
  obtain ⟨pin,yes⟩ := out _ List.mem_cons_self
  have next : Available (fun u => gates (input u) (base ++ code)) 24 (nextLen ∘ row) :=
    BitsTest.read_digits (fun _ mem => out _ (List.mem_cons_of_mem _ mem))
  have first := keep_word (first_length mat) code
  obtain ⟨adder,price,add⟩ := add_word_nine
    (widen_word first (fun u => ext_bound (row u)) 25)
    (widen_word next (fun u => next_bound (row u)) 25)
  refine ⟨code ++ adder,adder.length+pin,?_,?_,?_⟩
  · rw [List.length_append]
    omega
  · intro u
    rw [← List.append_assoc,keep_wire]
    exact yes u trivial
  rw [← List.append_assoc]
  exact add

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
