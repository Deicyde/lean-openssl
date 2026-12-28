module

public import TlsAuthentication.Foundations.GeneratorFirst
public import TlsAuthentication.Foundations.CopyMove

/-!
# A one-request generator experiment with a fixed host part and reply bit

The oracle appends its status bit and a length-prefixed vector of bytes to
the initial input. The final tag's low bit reads one actual payload wire.
All coordinates are fixed in the player before the sample is drawn.
-/

namespace TlsAuthentication.Foundations.Generator.Probe
open Targets Circuit Spec.TlsConn

variable {Ω S : Type}

@[expose] public def aux (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (ω : Ω) : Bits :=
  authorityInput d.game en.book ω ++ octets (serviceTape d plan ω)

@[expose] public def bit (bs : Bytes) (i : Nat) : Bool :=
  (bs[i/8]?.getD 0).toNat.testBit (i%8)

@[expose] public def request (k : Nat) : Oracle.Move :=
  ⟨0, k, List.replicate 32 0, []⟩

/-- Two constants, the auxiliary input, the success bit, the length header
and finally the desired bit's index within the response. -/
@[expose] public def address (width i : Nat) : Nat :=
  2 + width + 1 + (natBits 32).length + i

@[expose] public def readout (width i : Nat) : Oracle.Instruction :=
  ⟨⟨[], #v[address width i, 0, 0], [], [], []⟩, ⟨[], #v[0,0,0], [], [], []⟩⟩

@[expose] public def player (k width i : Nat) : Oracle.Player :=
  ⟨[Oracle.CopyMove.instruction k (request k)], readout width i⟩

private def raw (bs : Bytes) : Bits :=
  bs.flatMap fun b => (List.range 8).map b.toNat.testBit

private theorem raw_bit (bs : Bytes) (i : Nat) (inside : i < 8*bs.length) :
    wire (raw bs) i = bit bs i := by
  induction bs generalizing i with
  | nil => simp at inside
  | cons b bs ih =>
    rw [List.length_cons] at inside
    change wire (((List.range 8).map b.toNat.testBit) ++ raw bs) i = bit (b :: bs) i
    have n : ((List.range 8).map b.toNat.testBit).length = 8 := by simp
    by_cases h : i < 8
    · rw [wire, List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_range h,
          bit, show i/8 = 0 by omega, show i%8 = i by omega]
      rfl
    · rw [wire, List.getElem?_append_right (by omega), n]
      change wire (raw bs) (i-8) = _
      rw [ih _ (by omega), bit, bit, show i/8 = (i-8)/8+1 by omega,
          show i%8 = (i-8)%8 by omega]
      rfl

private theorem wire_reply (input : Bits) (bs : Bytes) (width i : Nat)
    (len : bs.length = 32) (size : input.length = width) (inside : i < 256) :
    wire (gates (input ++ true :: octets bs) []) (address width i) = bit bs i := by
  let pre := [false, true] ++ input ++ [true] ++ natBits 32
  have offset : address width i = pre.length + i := by
    simp only [address, pre, List.length_append, List.length_cons, List.length_nil, size]
  have full : gates (input ++ true :: octets bs) [] = pre ++ raw bs := by
    simp only [gates, List.foldl_nil, pre, octets, vectorBits, raw, len, List.append_assoc]
    rfl
  rw [offset, full, wire, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact raw_bit bs i (by omega)

private theorem guess_tag (input : Bits) (width i : Nat) :
    Oracle.guess (Oracle.eval (readout width i) input) ↔
      wire (gates input []) (address width i) = true := by
  change readNat (gates input []) [address width i, 0, 0] % 2 = 1 ↔ _
  have zero : wire (gates input []) 0 = false := rfl
  simp only [readNat, List.foldr_cons, List.foldr_nil, zero]
  cases wire (gates input []) (address width i) <;> decide

/-- The readout depends only on the auxiliary width and the success reply.
The test needs no access to the oracle's private state. -/
public theorem guess_reply {X : Type} {input : Bits} {k width i : Nat} {bs : Bytes}
    {step : X → Oracle.Move → X × Bits} {s : X}
    (reply : (step s (request k)).2 = true :: octets bs)
    (len : bs.length = 32) (size : input.length = width) (inside : i < 256) :
    Oracle.guess (Oracle.run (player k width i) input step s).2 ↔ bit bs i = true := by
  change Oracle.guess (Oracle.eval (readout width i)
    (input ++ (step s (Oracle.eval (Oracle.CopyMove.instruction k (request k)) input)).2)) ↔ _
  rw [Oracle.CopyMove.eval k (request k) (by decide : 0 < 8) (Nat.lt_two_pow_self (n := k)), reply,
    guess_tag, wire_reply input bs width i len size inside]

end TlsAuthentication.Foundations.Generator.Probe
