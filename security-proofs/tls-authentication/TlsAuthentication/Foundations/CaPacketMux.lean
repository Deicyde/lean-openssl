module

public import TlsAuthentication.Foundations.SignWireCost

/-!
# A NAND multiplexer bank with explicit operand addresses

Each bank can select between any two input register layouts using
one computed bit. A gate prepends its result, so all addresses refer
to the register state at that exact operation.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Lookup

/-- Four NANDs implementing "if selector then right else left". -/
@[expose] public def mux (selector left right : Nat) : Code :=
  [(selector,selector), (0,left+1), (selector+2,right+2), (0,1)]

private theorem mux_eq (xs : Bits) (s l r : Nat) :
    wire (run xs (mux s l r)) 0 = wire xs (if wire xs s then r else l) := by
  change (!((!(wire xs s && wire xs r)) && (!((!(wire xs s && wire xs s)) && wire xs l)))) =
    wire xs (if wire xs s then r else l)
  cases h : wire xs s <;> simp

/-- Produce outputs in reverse execution order. Output j consequently
lies in register 4*j and each bank has exactly 4*n gates. -/
@[expose] public def bank (s : Nat) (left right : Nat → Nat) (base : Nat) : Nat → Code
  | 0 => []
  | n+1 => bank s left right (base+1) n ++
      mux (4*n+s) (4*n+left base) (4*n+right base)

public theorem bank_length (s : Nat) (l r : Nat → Nat) (base n : Nat) :
    (bank s l r base n).length = 4*n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [bank,List.length_append,ih,Nat.mul_succ]
    rfl

public theorem bank_read (xs : Bits) (s : Nat) (l r : Nat → Nat)
    (base n i : Nat) (inside : i < n) :
    wire (run xs (bank s l r base n)) (4*i) =
      wire xs (if wire xs s then r (base+i) else l (base+i)) := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    rw [bank,run_append]
    cases i with
    | zero =>
      rw [Nat.mul_zero,mux_eq]
      have prev (k : Nat) : wire (run xs (bank s l r (base+1) n)) (4*n+k) = wire xs k := by
        have eq := wire_after xs (bank s l r (base+1) n) k
        rwa [bank_length] at eq
      rw [prev]
      split <;> exact prev _
    | succ i =>
      let f := mux (4*n+s) (4*n+l base) (4*n+r base)
      rw [show 4*(i+1) = f.length + 4*i from by
        have len : f.length = 4 := rfl
        omega,wire_after]
      rw [ih _ _ (by omega : i < n),show base+1+i=base+(i+1) by omega]

public theorem bank_uses {s cap : Nat} {l r : Nat → Nat}
    (hs : s ≤ cap) (hl : ∀ j, l j ≤ cap) (hr : ∀ j, r j ≤ cap) (base n : Nat) :
    Uses (bank s l r base n) (4*n+cap) := by
  induction n generalizing base with
  | zero => intro p h; cases h
  | succ n ih =>
    rw [bank]
    apply Uses.append ((ih _).weaken (by omega))
    intro p hp
    have := hl base
    have := hr base
    simp only [mux,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> constructor <;> omega

end TlsAuthentication.Foundations.Authority.Packet
