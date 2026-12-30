module

public import TlsAuthentication.Foundations.SignOnlineColumns
public import TlsAuthentication.Foundations.LookupGates

/-!
# Adding two available words

Each little-endian column uses two four-NAND exclusive-or circuits.
Their first intermediate results also supply a ninth NAND for the carry.
Only the low bits are required, so neither input needs a range bound.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Authority.Lookup
open Online (Available)

variable {A : Type} {input : A → Bits} {first : Code} {w : Nat} {f g : A → Nat}

private def cell (x y c : Nat) : Code :=
  [(x,y), (x+1,0), (y+2,1), (0,1), (0,c+4), (1,0), (c+6,1), (0,1), (7,3)]

private theorem here (b : Bool) (bs : Bits) : wire (b :: bs) 0 = b := rfl
private theorem later (b : Bool) (bs : Bits) (i : Nat) :
    wire (b :: bs) (i+1) = wire bs i := rfl

private theorem cell_ok (bs : Bits) (x y c : Nat) :
    let n := (wire bs x).toNat + (wire bs y).toNat + (wire bs c).toNat
    wire (run bs (cell x y c)) 1 = n.testBit 0 ∧
    wire (run bs (cell x y c)) 0 = decide (2 ≤ n) := by
  simp only [cell,Authority.Lookup.run,List.foldl_cons,List.foldl_nil,here,later]
  cases wire bs x <;> cases wire bs y <;> cases wire bs c <;> decide

private theorem bit_value (n : Nat) : (n.testBit 0).toNat = n % 2 := by
  rw [Nat.testBit_zero]
  by_cases h : n % 2 = 1
  · rw [decide_eq_true h,Bool.toNat_true,h]
  rw [decide_eq_false h,Bool.toNat_false]
  omega

private def carry (x y : Nat) (c : Bool) := decide (2 ≤ x%2 + y%2 + c.toNat)

private theorem upper (x y : Nat) (c : Bool) :
    (x + y + c.toNat)/2 = x/2 + y/2 + (carry x y c).toNat := by
  unfold carry
  by_cases h : 2 ≤ x%2 + y%2 + c.toNat
  · rw [decide_eq_true h,Bool.toNat_true]
    cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] at * <;> omega
  rw [decide_eq_false h,Bool.toNat_false]
  omega

private theorem higher (has : Available input (w+1) f) (code : Code) :
    Available (fun u => run (input u) code) w (fun u => f u / 2) := by
  intro j
  obtain ⟨k,read⟩ := has ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  exact ⟨code.length+k,fun u => (wire_after _ _ k).trans
    ((read u).trans (Nat.testBit_div_two _ _).symm)⟩

private theorem ripple (x : Available input w f) (y : Available input w g)
    (c : A → Bool) (k : Nat) (ok : ∀ u, wire (input u) k = c u) :
    ∃ tail : Code, tail.length ≤ 9*w ∧ Available (fun u => run (input u) tail) w
      (fun u => f u + g u + (c u).toNat) := by
  induction w generalizing input f g c k with
  | zero => exact ⟨[],Nat.le_refl _,fun j => Fin.elim0 j⟩
  | succ w ih =>
    obtain ⟨i,xi⟩ := x ⟨0,Nat.succ_pos _⟩
    obtain ⟨j,yj⟩ := y ⟨0,Nat.succ_pos _⟩
    let step := cell i j k
    have both (u : A) :
        wire (run (input u) step) 1 = (f u + g u + (c u).toNat).testBit 0 ∧
        wire (run (input u) step) 0 = carry (f u) (g u) (c u) := by
      have eq := cell_ok (input u) i j k
      simp only [xi,yj,ok,bit_value] at eq
      refine ⟨eq.1.trans ?_,eq.2⟩
      rw [Nat.testBit_zero,Nat.testBit_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    obtain ⟨tail,len,high⟩ := ih (higher x step) (higher y step)
      (fun u => carry (f u) (g u) (c u)) 0 (fun u => (both u).2)
    refine ⟨step ++ tail,?_,?_⟩
    · rw [List.length_append,show step.length = 9 from rfl]
      omega
    rintro ⟨a,ha⟩
    cases a with
    | zero =>
      refine ⟨tail.length+1,fun u => ?_⟩
      simp only [run_append,wire_after]
      exact (both u).1
    | succ n =>
      obtain ⟨p,read⟩ := high ⟨n,Nat.lt_of_succ_lt_succ ha⟩
      refine ⟨p,fun u => ?_⟩
      change wire (run (input u) (step ++ tail)) p = (f u + g u + (c u).toNat).testBit (n+1)
      rw [run_append,← Nat.testBit_div_two,upper]
      exact read u

public theorem add_word_nine (x : Available (fun u => gates (input u) first) w f)
    (y : Available (fun u => gates (input u) first) w g) :
    ∃ tail : Code, tail.length ≤ 9*w ∧
      Available (fun u => gates (input u) (first ++ tail)) w (fun u => f u + g u) := by
  obtain ⟨tail,len,sum⟩ := ripple x y (fun _ => false) (first.length+0)
    (fun u => wire_after (false :: true :: input u) first 0)
  refine ⟨tail,len,?_⟩
  have eq (u : A) : gates (input u) (first ++ tail) = run (gates (input u) first) tail :=
    run_append _ _ _
  simp only [eq]
  exact sum

public theorem add_word (x : Available (fun u => gates (input u) first) w f)
    (y : Available (fun u => gates (input u) first) w g) :
    ∃ tail : Code, tail.length ≤ 64*w ∧
      Available (fun u => gates (input u) (first ++ tail)) w (fun u => f u + g u) := by
  obtain ⟨tail,len,sum⟩ := add_word_nine x y
  exact ⟨tail,by omega,sum⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
