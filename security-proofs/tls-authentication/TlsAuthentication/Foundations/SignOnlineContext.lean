module

public import TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.LookupGates

/-!
# Reconstructing CertificateVerify messages from two flags and a digest

The two flags distinguish absent content, SHA-256 and SHA-384. A projected
source round always has a zero and a one available to insert the 98-byte
context. No digest wires need to have a particular value on idle steps.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Circuit Authority Spec.TlsConn

variable {A : Type} {q : Resources} {r : Round}
  {input : A → Bits} {pins : List Nat} {m : A → Oracle.Move}

@[expose] public def DigestRequest (q : Resources) (source : A → Bits)
    (m : A → Oracle.Move) : Prop :=
  Available source 3 (fun u => (m u).tag) ∧
  Available source (q.endpoint.log2 + 1) (fun u => (m u).index) ∧
  (∃ active wide, ∀ u, wire (source u) active = ((m u).left.length != 0) ∧
                      wire (source u) wide = ((m u).left.length == 146)) ∧
  ∀ j : Fin 48, ∀ b : Fin 8, ∃ i, ∀ u, ∀ h : 98+j.val < (m u).left.length,
    wire (source u) i = ((m u).left[98+j.val]'h).toNat.testBit b.val

private theorem length_bit {n : Nat} (h : n = 0 ∨ n = 130 ∨ n = 146) :
    ∀ j : Fin 16, n.testBit j.val =
      (if j.val = 4 then n == 146 else if (130 : Nat).testBit j.val then n != 0 else false) := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem constant (r : Round) (pins : List Nat) (input : A → Bits) (b : Bool) :
    ∃ i, ∀ u, wire (lines r pins input u) i = b := by
  refine ⟨r.code.length + (if b then 1 else 0),?_⟩
  intro u
  refine Eq.trans (Lookup.wire_after (false :: true :: Exact.tape pins (input u))
    r.code (if b then 1 else 0)) ?_
  cases b <;> rfl

private theorem initial {xs : Bytes} (h : Format xs) {j : Nat} (hj : j < 98)
    (ok : j < xs.length) :
    xs[j] = marker[j]'(by rwa [marker_length]) := by
  rcases h with rfl | ⟨digest,rfl,_⟩
  · contradiction
  rw [List.getElem_append_left (by rwa [marker_length])]

public theorem DigestRequest.expand (req : DigestRequest q (lines r pins input) m)
    (shape : ∀ u, Format (m u).left) : Request q (lines r pins input) m := by
  obtain ⟨tag,index,⟨active,wide,flags⟩,digest⟩ := req
  refine ⟨tag,index,?_,?_⟩
  · intro j
    obtain ⟨off,hzero⟩ := constant r pins input false
    refine ⟨if j.val = 4 then wide else if (130 : Nat).testBit j.val then active else off,?_⟩
    intro u
    rw [length_bit (shape u).length j]
    split
    · exact (flags u).2
    split
    · exact (flags u).1
    · exact hzero u
  intro j b
  by_cases start : j.val < 98
  · obtain ⟨i,eq⟩ := constant r pins input
      ((marker[j.val]'(by rwa [marker_length])).toNat.testBit b.val)
    exact ⟨i,fun u h => by rw [eq,initial (shape u) start h]⟩
  obtain ⟨i,eq⟩ := digest ⟨j.val-98,by omega⟩ b
  refine ⟨i,?_⟩
  intro u h
  have e := eq u
  simp only [Nat.add_sub_of_le (Nat.le_of_not_lt start)] at e
  exact e h

end TlsAuthentication.Foundations.Signatures.Order.Online
