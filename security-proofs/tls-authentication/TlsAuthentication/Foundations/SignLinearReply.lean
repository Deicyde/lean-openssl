module

public import TlsAuthentication.Foundations.SignLinearFormat

/-!
# A linear gate bound for the response of one passive command

Use one comparison shared by all result bits, even when both the count
and the identity of the command vary over the family of runs. Reuse
the nonzero flag in both variable positions of a drain result.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Circuit Source

variable {A : Type} {b : Board A} {xs ys : A → Bits} {flag : A → Bool}

public theorem Board.reads.congr (h : b.reads xs) (eq : ∀ u, xs u = ys u) : b.reads ys :=
  funext eq ▸ h

public theorem Board.constants.fixed (base : b.constants) (bits : Bits) :
    b.reads (fun _ => bits) := fun i => base (wire bits i)

public theorem Board.reads.cons (tail : b.reads xs) (head : b.line flag) :
    b.reads (fun u => flag u :: xs u) := by
  intro j
  cases j with
  | zero => exact head
  | succ j => exact tail j

public theorem Board.reads.append (left : b.reads xs) (right : b.reads ys) {n : Nat}
    (len : ∀ u, (xs u).length = n) : b.reads (fun u => xs u ++ ys u) := by
  intro j
  by_cases early : j < n
  · apply (left j).congr
    intro u
    rw [wire,wire,List.getElem?_append_left (by rwa [len])]
  apply (right (j-n)).congr
  intro u
  rw [wire,wire,List.getElem?_append_right (by rw [len]; omega),len]

private theorem read_drain (base : b.constants) (h : b.line flag) :
    b.reads (fun u => drained (flag u)) := by
  have last := (base.fixed [true,false,false]).cons h
  exact (((((last.cons (base false)).cons (base true)).cons h).cons (base true)).cons (base false))

private theorem group (b : Board A) (n k : Nat) (out : Nat → A → Bool)
    (gate : ∀ i, i < n → ∀ c m, Extends b c m →
      ∃ d, Extends c d k ∧ d.line (out i)) :
    ∃ c, Extends b c (k*n) ∧ ∀ i, i < n → c.line (out i) := by
  induction n with
  | zero => exact ⟨b,same _ _,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨c,first,old⟩ := ih (fun i hi => gate i (by omega))
    obtain ⟨d,last,current⟩ := gate n (by omega) c _ first
    rw [Nat.mul_succ]
    refine ⟨d,first.then_do last,?_⟩
    intro i hi
    by_cases eq : i = n
    · rw [eq]; exact current
    exact last.keep (old i (by omega))

private theorem scalar_bit {past : A → Bits} {r : Round}
    (base : b.constants) (regs : b.reads (fun u => gates (past u) r.code))
    (lt : b.line (fun u =>
      decide (readNat (gates (past u) r.code) r.count < r.packet.length)))
    (width j : Nat) :
    ∃ c, Extends b c 8 ∧ c.line (fun u => (result r (past u) width).testBit j) := by
  have raw := data_bit base regs r.count j
  have tag := data_bit base regs r.tag.toList 1
  obtain ⟨mid,left,clipped⟩ := choose lt raw (base (r.packet.length.testBit j))
  have value : mid.line (fun u => (effective r (past u)).testBit j) := by
    apply clipped.congr
    intro u
    simp only [effective,decide_eq_true_eq]
    split
    · rename_i h
      rw [Nat.min_eq_left (Nat.le_of_lt h)]
    · rename_i h
      rw [Nat.min_eq_right (Nat.le_of_not_lt h)]
  let alternative : Nat := if width = 10 then 5 else 0
  obtain ⟨c,right,all⟩ := choose (left.keep tag) value (left.consts base (alternative.testBit j))
  refine ⟨c,left.then_do right,?_⟩
  apply all.congr
  intro u
  unfold result Source.control
  split <;> rfl

private theorem positions {value : A → Nat} {n : Nat} (base : b.constants)
    (h : ∀ i, i < n → b.line (fun u => (value u).testBit i)) :
    b.reads (fun u => (List.range n).map (value u).testBit) := by
  intro i
  by_cases valid : i < n
  · apply (h i valid).congr
    intro u
    rw [wire,List.getElem?_map,List.getElem?_range valid]
    rfl
  apply (base false).congr
  intro u
  rw [wire,List.getElem?_eq_none (by rw [List.length_map,List.length_range]; omega)]
  rfl

@[expose] public def replyFee (r : Round) := 4*r.argument.length + 12*r.count.length + 25

public theorem reply {past : A → Bits} {r : Round} {width : Nat}
    (base : b.constants) (regs : b.reads (fun u => gates (past u) r.code))
    (pass : ∀ u, 2 ≤ control r (past u) ∧ control r (past u) < 5)
    (len : ∀ u, (Passive.response r (past u)).length = width) :
    ∃ c, Extends b c (replyFee r) ∧ c.reads (fun u => Passive.response r (past u)) := by
  have form := fun u => format (pass u) (len u)
  by_cases odd : width = 9
  · obtain ⟨c,ex,nonempty⟩ := nonzero base regs r.argument
    refine ⟨c,ex.weaken (by unfold replyFee; omega),?_⟩
    apply (read_drain (ex.consts base) nonempty).congr
    intro u
    rw [(form u).1,ite_eq_left odd]
    rfl
  obtain ⟨mid,compare,lt⟩ := below base regs r.count r.packet.length
  let n := min (digits width) (r.count.length+3)
  let value := fun u => result r (past u) width
  obtain ⟨c,ex,lines⟩ := group mid n 8 (fun j u => (value u).testBit j)
    (fun j _ _ _ h => scalar_bit ((compare.then_do h).consts base)
      ((compare.then_do h).bits regs) (h.keep lt) width j)
  have constants := (compare.then_do ex).consts base
  have written := positions (value := value) (n := n) constants lines
  have encoded := (constants.fixed (header width)).append written (n := (header width).length)
    (fun _ => rfl)
  refine ⟨c,(compare.then_do ex).weaken (by unfold replyFee; unfold n; omega),?_⟩
  apply encoded.congr
  intro u
  rw [(form u).1,ite_eq_right odd,show n = digits width from Nat.min_eq_left (form u).2]
  rfl

public theorem layer {past : A → Bits} {r : Round} {width : Nat}
    (base : b.constants) (available : b.reads past)
    (pass : ∀ u, 2 ≤ control r (past u) ∧ control r (past u) < 5)
    (len : ∀ u, (Passive.response r (past u)).length = width) :
    ∃ c, Extends b c (r.code.length + replyFee r) ∧
      c.reads (fun u => Passive.response r (past u)) := by
  obtain ⟨s,step,regs⟩ := evaluate base available r
  obtain ⟨c,more,out⟩ := reply (step.consts base) regs pass len
  exact ⟨c,step.then_do more,out⟩

end TlsAuthentication.Foundations.Signatures.Order.Linear
