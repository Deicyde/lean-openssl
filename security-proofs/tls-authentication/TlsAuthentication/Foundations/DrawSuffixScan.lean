module

public import TlsAuthentication.Foundations.CaPacketMux

/-!
# A NAND scan that keeps the last marked block

Each step tests a whole block for a nonzero bit. A positive test
replaces a bank of registers with an overlapping slice of the input.
Later empty blocks leave that bank alone. The proof never requires
the contents of the registers before the first positive test.
-/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Circuit Authority.Lookup Authority.Packet

@[expose] public def anyBit (src : Nat → Nat) : Nat → Code
  | 0 => [(0,0),(0,1),(0,0)]
  | n+1 => anyBit src n ++
      [(0,0),(3*n+4+src n,3*n+4+src n),(0,1)]

public theorem anyBit_length (src : Nat → Nat) (n : Nat) :
    (anyBit src n).length = 3*n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [anyBit,List.length_append,ih]; simp; omega

private theorem add_bit (xs : Bits) (i : Nat) :
    wire (run xs [(0,0),(i+1,i+1),(0,1)]) 0 = true ↔
      wire xs 0 = true ∨ wire xs i = true := by
  change (!((!(wire xs i && wire xs i)) && (!(wire xs 0 && wire xs 0)))) = true ↔ _
  cases wire xs i <;> cases wire xs 0 <;> decide

public theorem anyBit_read (xs : Bits) (src : Nat → Nat) (n : Nat) :
    wire (run xs (anyBit src n)) 0 = true ↔ ∃ i, i < n ∧ wire xs (src i) = true := by
  induction n with
  | zero =>
    change (!((!((!(wire xs 0 && wire xs 0)) && wire xs 0)) &&
      (!((!(wire xs 0 && wire xs 0)) && wire xs 0)))) = true ↔ _
    cases wire xs 0 <;> simp
  | succ n ih =>
    rw [anyBit,run_append,show 3*n+4+src n = (anyBit src n).length + src n + 1 by
      rw [anyBit_length]; omega,add_bit,wire_after,ih]
    constructor
    · rintro (⟨i,lt,hit⟩ | hit)
      · exact ⟨i,by omega,hit⟩
      exact ⟨n,by omega,hit⟩
    · rintro ⟨i,lt,hit⟩
      by_cases h : i = n
      · exact .inr (h ▸ hit)
      · exact .inl ⟨i,by omega,hit⟩

public theorem anyBit_uses {src : Nat → Nat} {cap : Nat} (bound : ∀ i, src i ≤ cap) (n : Nat) :
    Uses (anyBit src n) (3*n+3+cap) := by
  induction n with
  | zero => simp [anyBit,Uses]; omega
  | succ n ih =>
    rw [anyBit]
    apply Uses.append (ih.weaken (by omega))
    intro p hp
    have := bound n
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only <;> constructor <;> omega

@[expose] public def perBlock (m w : Nat) := 3*m+3+4*w

@[expose] public def slide (src : Nat → Nat) (m w k : Nat) : Code :=
  let data := fun j => k * perBlock m w + src (k*m+j)
  anyBit (fun i => data (271+i)) m ++
    bank 0 (fun j => 3*m+3 + 4*(min j w))
      (fun j => 3*m+3 + data (min j w)) 0 w

@[expose] public def scan (src : Nat → Nat) (m w : Nat) : Nat → Code
  | 0 => []
  | n+1 => scan src m w n ++ slide src m w n

public theorem scan_length (src : Nat → Nat) (m w n : Nat) :
    (scan src m w n).length = n * perBlock m w := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,List.length_append,ih,slide,List.length_append,anyBit_length,
      bank_length,Nat.succ_mul n]; rfl

@[expose] public def Marked (xs : Bits) (src : Nat → Nat) (m k : Nat) :=
  ∃ i, i < m ∧ wire xs (src (k*m+(271+i))) = true

open scoped Classical in
public theorem update (xs : Bits) (src : Nat → Nat) (m w n j : Nat) (lt : j < w) :
    wire (run xs (scan src m w (n+1))) (4*j) =
      if _ : Marked xs src m n then wire xs (src (n*m+j))
      else wire (run xs (scan src m w n)) (4*j) := by
  let ys := run xs (scan src m w n)
  let pins := fun i => n * perBlock m w + src (n*m+(271+i))
  have past (i : Nat) : wire ys (n * perBlock m w + i) = wire xs i := by
    rw [← scan_length]; exact wire_after _ _ _
  have choice : wire (run ys (anyBit pins m)) 0 = true ↔ Marked xs src m n := by
    rw [anyBit_read]
    simp only [pins,past,Marked]
  have old (i : Nat) : wire (run ys (anyBit pins m)) (3*m+3+i) = wire ys i := by
    have e := wire_after ys (anyBit pins m) i
    rwa [anyBit_length] at e
  rw [scan,run_append,slide,run_append,bank_read _ _ _ _ _ _ _ lt]
  simp only [Nat.zero_add,Nat.min_eq_left (Nat.le_of_lt lt)]
  split
  · rename_i on
    rw [dite_eq_left (choice.mp on)]
    exact (old _).trans (past _)
  · rename_i off
    rw [dite_eq_right (fun yes => off (choice.mpr yes))]
    exact old _

public theorem last_mark {xs : Bits} {src : Nat → Nat} {m w n k j : Nat}
    (marked : Marked xs src m k) (last : ∀ i, k < i → i < n → ¬ Marked xs src m i)
    (within : k < n) (lt : j < w) :
    wire (run xs (scan src m w n)) (4*j) = wire xs (src (k*m+j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [update _ _ _ _ _ _ lt]
    by_cases eq : n = k
    · subst n
      rw [dite_eq_left marked]
    · have prev : k < n := by omega
      rw [dite_eq_right (last n prev (by omega))]
      exact ih (fun i hi hi' => last i hi (by omega)) prev

public theorem scan_uses {src : Nat → Nat} {cap : Nat} (bound : ∀ i, src i ≤ cap)
    (m w n : Nat) : Uses (scan src m w n) (n * perBlock m w + cap + 4*w) := by
  induction n with
  | zero => intro p hp; cases hp
  | succ n ih =>
    rw [scan,Nat.succ_mul n,slide]
    apply Uses.append (ih.weaken (by omega))
    have test := anyBit_uses (src := fun i => n * perBlock m w + src (n*m+(271+i)))
      (cap := n * perBlock m w + cap) (fun i => Nat.add_le_add_left (bound _) _) m
    apply Uses.append (test.weaken (by unfold perBlock; omega))
    refine Uses.weaken (bank_uses (cap := 3*m+3 + n*perBlock m w + cap + 4*w)
      (Nat.zero_le _) ?_ ?_ 0 w) ?_
    · intro j; have := Nat.min_le_right j w; omega
    · intro j; have := bound (n*m+min j w); dsimp only; omega
    · unfold perBlock; omega

end TlsAuthentication.Foundations.Generator.Suffix
