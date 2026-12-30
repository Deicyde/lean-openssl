module

public import TlsAuthentication.Foundations.SignLinearBoard

/-!
# Shared comparison against a fixed integer

The borrow bit starts at zero. At each little-endian input bit it is
updated by a four-gate selector. Oversized capacities and empty words
are handled by the remaining high part of the constant.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Circuit

variable {A : Type} {b : Board A} {xs : A → Bits}

public theorem data_bit (base : b.constants) (available : b.reads xs)
    (indices : List Nat) (j : Nat) :
    b.line (fun u => (readNat (xs u) indices).testBit j) := by
  induction indices generalizing j with
  | nil =>
    apply (base false).congr
    intro u
    change false = Nat.testBit 0 _
    simp
  | cons i is ih =>
    cases j with
    | zero =>
      apply (available i).congr
      intro u
      change wire (xs u) i =
        (2*readNat (xs u) is + if wire (xs u) i then 1 else 0).testBit 0
      rw [Nat.testBit_zero]
      cases wire (xs u) i <;> simp <;> omega
    | succ j =>
      apply (ih j).congr
      intro u
      rw [← Nat.testBit_div_two]
      apply congrArg (fun n : Nat => n.testBit j)
      change _ = (2*readNat (xs u) is + if wire (xs u) i then 1 else 0) / 2
      split <;> omega

private def update (k : Nat) (x carry : Bool) :=
  if x then (if k%2 = 0 then false else carry) else (if k%2 = 0 then carry else true)

private theorem arithmetic (n k : Nat) (x carry : Bool) :
    decide (n < k/2 + if update k x carry then 1 else 0) =
      decide (2*n + (if x then 1 else 0) < k + if carry then 1 else 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases x <;> cases carry <;> by_cases even : k%2 = 0 <;> simp [update,even] <;> omega

private theorem borrow (base : b.constants) (available : b.reads xs) (indices : List Nat)
    (k : Nat) {carry : A → Bool} (old : b.line carry) :
    ∃ c, Extends b c (4*indices.length) ∧
      c.line (fun u => decide (readNat (xs u) indices < k + if carry u then 1 else 0)) := by
  induction indices generalizing b k carry with
  | nil =>
    refine ⟨b,same _ _,?_⟩
    by_cases eq : k = 0
    · apply old.congr
      intro u
      cases carry u <;> simp [eq,readNat]
    apply (base true).congr
    intro u
    symm
    apply decide_eq_true
    change 0 < k + (if carry u then 1 else 0)
    omega
  | cons i is ih =>
    have yes : b.line (fun u => if k%2 = 0 then false else carry u) := by
      by_cases h : k%2 = 0
      · simpa only [ite_eq_left h] using (base false)
      simpa only [ite_eq_right h] using old
    have no : b.line (fun u => if k%2 = 0 then carry u else true) := by
      by_cases h : k%2 = 0
      · simpa only [ite_eq_left h] using old
      simpa only [ite_eq_right h] using (base true)
    obtain ⟨mid,step,next⟩ := choose (available i) yes no
    have moved : mid.line (fun u => update k (wire (xs u) i) (carry u)) := next
    obtain ⟨c,rest,last⟩ := ih (step.consts base) (step.bits available) (k/2) moved
    refine ⟨c,(step.then_do rest).weaken (by rw [List.length_cons]; omega),?_⟩
    apply last.congr
    intro u
    exact arithmetic (readNat (xs u) is) k (wire (xs u) i) (carry u)

public theorem below (base : b.constants) (available : b.reads xs) (indices : List Nat)
    (k : Nat) :
    ∃ c, Extends b c (4*indices.length) ∧
      c.line (fun u => decide (readNat (xs u) indices < k)) := by
  obtain ⟨c,more,out⟩ := borrow base available indices k (base false)
  exact ⟨c,more,out⟩

public theorem nonzero (base : b.constants) (available : b.reads xs) (indices : List Nat) :
    ∃ c, Extends b c (4*indices.length+1) ∧
      c.line (fun u => decide (0 < readNat (xs u) indices)) := by
  obtain ⟨mid,step,zeroBit⟩ := below base available indices 1
  obtain ⟨c,last,out⟩ := nand zeroBit zeroBit
  refine ⟨c,step.then_do last,?_⟩
  apply out.congr
  intro u
  apply Bool.eq_iff_iff.mpr
  simp
  omega

end TlsAuthentication.Foundations.Signatures.Order.Linear
