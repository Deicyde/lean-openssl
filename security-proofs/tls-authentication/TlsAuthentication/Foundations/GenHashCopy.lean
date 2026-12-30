module

public import TlsAuthentication.Foundations.GenHashCompile
import all TlsAuthentication.Foundations.GeneratorProbeWire
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsProgram
import all TlsAuthentication.Targets.Adversary

/-!
# Copying the challenged bytes into a fixed transcript context

The header bits and the bytes outside the challenge interval use
constant wires. Inside the interval the payload starts after the two
constant registers and the encoded length of the 32-byte challenge.
No preprocessing gates or row-dependent output indices are needed.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Signatures.Order BitsTest

variable {A : Type} {n out : A → Bytes}

private theorem fixed_wire (xs : Bits) (v : Bool) :
    wire (gates xs []) (if v then 1 else 0) = v := by
  cases v <;> rfl

private theorem nonce_wire {bs : Bytes} {j b : Nat}
    (size : bs.length = 32) (idx : j < 32) (bit : b < 8) :
    wire (gates (octets bs) []) ((false :: true :: natBits 32).length + (8*j+b)) =
      (bs[j]?.getD 0).toNat.testBit b := by
  have split : gates (octets bs) [] = (false :: true :: natBits 32) ++ Probe.raw bs := by
    simp only [gates,List.foldl_nil,octets,vectorBits,Probe.raw,size]
    rfl
  rw [split,wire,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  have exact := Probe.raw_bit bs (8*j+b) (by omega)
  rw [Probe.bit,show (8*j+b)/8 = j by omega,show (8*j+b)%8 = b by omega] at exact
  exact exact

public theorem copy_visible (width : Nat) (len : ∀ x, (n x).length = 32)
    (same : ∃ pre post : Bytes, ∀ x, out x = pre ++ n x ++ post) :
    BitsTest.Visible (fun x => gates (octets (n x)) []) (BitsTest.bytes width out) := by
  obtain ⟨pre,post,same⟩ := same
  intro col member
  rcases List.mem_append.mp member with header | payload
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp header
    let value := (pre.length + 32 + post.length).testBit i.val
    refine ⟨if value then 1 else 0,?_⟩
    intro x _
    change wire (gates (octets (n x)) []) _ = (out x).length.testBit i.val
    rw [same x,List.length_append,List.length_append,len x]
    exact fixed_wire _ value
  obtain ⟨j,_,entry⟩ := List.mem_flatMap.mp payload
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp entry
  have bit : b < 8 := List.mem_range.mp hb
  by_cases left : j < pre.length
  · let value := (pre[j]?.getD 0).toNat.testBit b
    refine ⟨if value then 1 else 0,?_⟩
    intro x _
    simp only [octet,same x,List.append_assoc,List.getElem?_append_left left]
    exact fixed_wire _ value
  by_cases mid : j < pre.length + 32
  · refine ⟨(false :: true :: natBits 32).length + (8*(j-pre.length)+b),?_⟩
    intro x _
    have inside : j < (pre ++ n x).length := by rwa [List.length_append,len x]
    simp only [octet,same x,List.getElem?_append_left inside,
      List.getElem?_append_right (Nat.le_of_not_gt left)]
    exact nonce_wire (len x) (by omega) bit
  let value := (post[j-(pre.length+32)]?.getD 0).toNat.testBit b
  refine ⟨if value then 1 else 0,?_⟩
  intro x _
  have after : (pre ++ n x).length ≤ j := by rw [List.length_append,len x]; omega
  simp only [octet,same x,List.getElem?_append_right after,List.length_append,len x]
  exact fixed_wire _ value

public theorem copy_nonce (width : Nat) (len : ∀ x, (n x).length = 32)
    (same : ∃ pre post : Bytes, ∀ x, out x = pre ++ n x ++ post) :
    BitsTest.Testable 1 0 (octets ∘ n) (BitsTest.bytes width out) := by
  refine ⟨[],Nat.le_refl _,?_⟩
  intro col member
  obtain ⟨i,read⟩ := copy_visible width len same col member
  refine ⟨i,?_⟩
  intro value x y hx hy
  exact (read x hx.1).symm.trans (hx.2.trans (hy.2.symm.trans (read y hy.1)))

end TlsAuthentication.Foundations.Generator.Machine
