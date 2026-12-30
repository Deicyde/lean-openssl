module

public import TlsAuthentication.Foundations.SignBitsFields

/-! # Full two-output instruction and its price

The shared code of each half, every read address, all available packet
positions and the active length count towards the original work limit.
Both halves see exactly the same public input and prior replies.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

public structure Plan where
  front : Code
  back : Code
  depth : Nat

@[expose] public def frontCost (n depth base : Nat) := base + gatesFor depth * headCount n
@[expose] public def backCost (w depth base : Nat) := base + gatesFor depth * (16+8*w)

@[expose] public def Fits (n w depth base : Nat) :=
  frontCost n depth base ≤ n*n ∧ backCost w depth base ≤ n*n

@[expose] public def price (n w depth base : Nat) :=
  bill n (frontCost n depth base) (headCount n) + bill n (backCost w depth base) (tailCount w)

variable {A : Type} {input : A → Bits} {m : A → Oracle.Move} {q : Resources}
  {w base : Nat} {p : Plan}

@[expose] public def Handles (q : Resources) (w : Nat) (p : Plan)
    (input : A → Bits) (m : A → Oracle.Move) : Prop :=
  Simple (fun u => gates (input u) p.front) (left q m) p.depth ∧
  Simple (fun u => gates (input u) p.back) (right w m) p.depth

public theorem instruction (low : 2^24 ≤ q.endpoint) (max : w ≤ 65535)
    (room : Fits q.endpoint w p.depth base)
    (front : p.front.length ≤ base) (back : p.back.length ≤ base)
    (handles : Handles q w p input m)
    (width : ∀ u, (input u).length ≤ q.endpoint*q.endpoint)
    (size : ∀ u, (m u).tag < 8 ∧ (m u).index ≤ q.endpoint ∧
      (m u).left.length ≤ 146 ∧ (m u).right.length ≤ w) :
    ∃ op : Oracle.Instruction, op.size ≤ price q.endpoint w p.depth base ∧
      ∀ u, Oracle.eval op (input u) = m u := by
  obtain ⟨c,hc,ac⟩ := compute (input := input) p.front handles.1
  obtain ⟨d,hd,ad⟩ := compute (input := input) p.back handles.2
  obtain ⟨r,re,rf,read⟩ := head_round ac
    (fun u => ⟨(size u).1,(size u).2.1,(size u).2.2.1⟩)
  obtain ⟨s,se,sf,out⟩ := tail_round ad (fun u => (size u).2.2.2) max
  have one : r.code.length ≤ frontCost q.endpoint p.depth base := by
    rw [re]
    rw [left_length] at hc
    exact Nat.le_trans hc (Nat.add_le_add_right front _)
  have two : s.code.length ≤ backCost w p.depth base := by
    rw [se]
    rw [right,bytes_length] at hd
    exact Nat.le_trans hd (Nat.add_le_add_right back _)
  let op : Oracle.Instruction := ⟨r,s⟩
  refine ⟨trimmed q.endpoint op,Nat.add_le_add (trim_size low one rf) (trim_size low two sf),?_⟩
  intro u
  rw [trim_eval (m := op) (width u) (Nat.le_trans one room.1) (Nat.le_trans two room.2)]
  obtain ⟨x,y,z⟩ := read u
  simp only [Oracle.eval,op,x,y,z,out u]

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
