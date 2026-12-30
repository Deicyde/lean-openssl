module

public import TlsAuthentication.Foundations.SignLocateWire
public import TlsAuthentication.Foundations.SignLocateFrames
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic

/-!
# A conditional byte shift in the shared register file

A window exposes every remaining byte relative to the current offset.
Only in-range bytes constrain the output. For each such bit the first
read selects a displacement and the second reads the indicated source.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit BitsTest Authority.Lookup
open Observed (read_bit)
open Authority.Machine (compute_suffix)

variable {A : Type} {bytes : A → Bytes} {input src : A → Bits} {base : Code}
  {start : A → Nat} {bound pin : Nat} {flag : A → Bool}

@[expose] public def Window (bytes : A → Bytes) (src : A → Bits) (start : A → Nat) : Prop :=
  ∀ j, ∀ b : Fin 8, ∃ i, ∀ u, start u + j < (bytes u).length →
    wire (src u) i = ((bytes u)[start u + j]?.getD 0).toNat.testBit b.val

public theorem Window.keep (before : Window bytes (fun u => gates (input u) base) start)
    (extra : Code) :
    Window bytes (fun u => gates (input u) (base ++ extra)) start := by
  intro j b
  obtain ⟨i,read⟩ := before j b
  exact ⟨extra.length+i,fun u hu => (keep_wire _ _ _ _ _).trans (read u hu)⟩

public theorem Window.advance (before : Window bytes src start) (delta : Nat) :
    Window bytes src (fun u => start u + delta) := by
  intro j b
  simpa only [Nat.add_assoc] using before (delta+j) b

private def column (bytes : A → Bytes) (start : A → Nat) (j : Nat) (b : Fin 8) : Bit A :=
  ⟨fun u => start u + j < (bytes u).length,
    fun u => ((bytes u)[start u + j]?.getD 0).toNat.testBit b.val⟩

private def byByte (bytes : A → Bytes) (start : A → Nat) (js : List Nat) : List (Bit A) :=
  js.flatMap fun j => List.ofFn (column bytes start j)

private theorem byByte_length (bytes : A → Bytes) (start : A → Nat) (js : List Nat) :
    (byByte bytes start js).length = 8 * js.length := by
  unfold byByte
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

public theorem slide_once (width : ∀ u, (bytes u).length ≤ bound)
    (before : Window bytes (fun u => gates (input u) base) start)
    (sel : ∀ u, wire (gates (input u) base) pin = flag u) (delta : Nat) :
    ∃ tail : Code, tail.length ≤ 48*bound ∧
      Window bytes (fun u => gates (input u) (base ++ tail))
        (fun u => start u + (if flag u then delta else 0)) := by
  let shifted := fun u => start u + (if flag u then delta else 0)
  have easy : Simple (fun u => gates (input u) base) (byByte bytes shifted (List.range bound)) 2 := by
    intro f hf
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hf
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp mem
    refine ⟨pin,?_⟩
    intro bit
    obtain ⟨idx,hidx⟩ := before ((if bit then delta else 0) + j) b
    refine read_bit idx (by decide) ?_
    intro u hu
    have eq := (sel u).symm.trans hu.2
    have ok := hu.1
    simp only [column,shifted,eq,Nat.add_assoc] at ok ⊢
    exact hidx u ok
  obtain ⟨tail,len,visible⟩ := compute_suffix (input := input) base easy
  refine ⟨tail,?_,?_⟩
  · rw [byByte_length,List.length_range,← Nat.mul_assoc] at len
    exact len
  intro j b
  by_cases fit : j < bound
  · exact visible (column bytes shifted j b)
      (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr fit,List.mem_ofFn.mpr ⟨b,rfl⟩⟩)
  refine ⟨0,fun u hu => ?_⟩
  have := width u
  omega

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
