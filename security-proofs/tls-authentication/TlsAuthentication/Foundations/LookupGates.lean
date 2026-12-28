module

public import TlsAuthentication.Foundations.Extract

/-!
# NAND lookup, row comparisons

Each comparison starts at true and extends by one input bit at a time.
One new gate negates the input, then two implement conjunction with the
selected literal. A gate prepends its result, shifting every old address.
-/

namespace TlsAuthentication.Foundations.Authority.Lookup
open Targets Circuit Spec.TlsConn

public abbrev Row := Bits × Bytes
public abbrev Code := List (Nat × Nat)

@[expose] public def run (bits : Bits) (code : Code) : Bits :=
  code.foldl (fun xs g => (!(wire xs g.1 && wire xs g.2)) :: xs) bits

public theorem run_append (xs : Bits) (a b : Code) : run xs (a ++ b) = run (run xs a) b :=
  List.foldl_append

public theorem wire_after (xs : Bits) (code : Code) (i : Nat) :
    wire (run xs code) (code.length + i) = wire xs i := by
  induction code generalizing xs i with
  | nil => rw [List.length_nil, Nat.zero_add]; rfl
  | cons g code ih =>
    rw [List.length_cons, Nat.add_right_comm, Nat.add_assoc]
    exact ih ((!(wire xs g.1 && wire xs g.2)) :: xs) (i+1)

@[expose] public def Uses (code : Code) (n : Nat) : Prop :=
  ∀ p ∈ code, p.1 ≤ n ∧ p.2 ≤ n

public theorem Uses.weaken {code : Code} {n m : Nat} (h : Uses code n)
    (le : n ≤ m) : Uses code m := by
  intro p hp
  exact ⟨Nat.le_trans (h p hp).1 le, Nat.le_trans (h p hp).2 le⟩

public theorem Uses.append {a b : Code} {n : Nat} (ha : Uses a n) (hb : Uses b n) :
    Uses (a ++ b) n := by
  intro p hp
  exact (List.mem_append.mp hp).elim (ha p) (hb p)

@[expose] public def stride (n : Nat) := 3 * n + 1

@[expose] public def Agrees (width : Nat) (x y : Bits) : Prop :=
  ∀ i, i < width → wire x i = wire y i

@[expose] public def literal (key : Bool) (i : Nat) : Code :=
  [(i,i), (1, if key then i+1 else 0), (0,0)]

private theorem here (b : Bool) (xs : Bits) : wire (b :: xs) 0 = b := rfl
private theorem later (b : Bool) (xs : Bits) (i : Nat) : wire (b :: xs) (i+1) = wire xs i := rfl

private theorem literal_ok (key : Bool) (xs : Bits) (i : Nat) :
    wire (run xs (literal key i)) 0 = true ↔ wire xs 0 = true ∧ wire xs i = key := by
  cases key <;>
    simp only [literal, run, List.foldl_cons, List.foldl_nil, here, later, Bool.false_eq_true,
      ↓reduceIte] <;>
    cases wire xs i <;> cases wire xs 0 <;> decide

@[expose] public def checkKey (base : Nat) (key : Bits) : Nat → Code
  | 0 => [(base,base)]
  | n+1 => checkKey base key n ++ literal (wire key n) (stride n + (base+2+n))

public theorem check_length (base : Nat) (key : Bits) (n : Nat) :
    (checkKey base key n).length = stride n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checkKey, List.length_append, ih]
    change stride n + 3 = stride (n+1)
    unfold stride
    omega

public theorem check_uses (base : Nat) (key : Bits) (n : Nat) :
    Uses (checkKey base key n) (base + stride n + n + 2) := by
  induction n with
  | zero =>
    intro p hp
    simp only [checkKey, List.mem_singleton] at hp
    subst p
    exact ⟨by omega, by omega⟩
  | succ n ih =>
    rw [checkKey]
    apply Uses.append (ih.weaken (by unfold stride; omega))
    intro p hp
    simp only [literal, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> unfold stride <;> simp only <;> (first | omega | split <;> omega)

public theorem check_correct (base : Nat) (key input xs : Bits) (n : Nat)
    (zero : wire xs base = false) (reads : ∀ i, wire xs (base+2+i) = wire input i) :
    wire (run xs (checkKey base key n)) 0 = true ↔ Agrees n input key := by
  induction n with
  | zero =>
    simp [checkKey, run, here, zero, Agrees]
  | succ n ih =>
    rw [checkKey, run_append, literal_ok, ih, ← check_length base key n, wire_after, reads]
    constructor
    · rintro ⟨h, eq⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact eq
      · exact h i lt
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

end TlsAuthentication.Foundations.Authority.Lookup
