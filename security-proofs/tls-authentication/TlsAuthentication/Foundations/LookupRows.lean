module

public import TlsAuthentication.Foundations.LookupGates

/-!
# Shared row matches and output selection

A marker is computed once per row. Each output bit is the OR of those
markers whose row has that bit set. A match therefore contributes its
actual byte string, even when the same row occurs more than once.
-/

namespace TlsAuthentication.Foundations.Authority.Lookup
open Targets Circuit Spec.TlsConn

@[expose] public def Marks (w : Nat) (input xs : Bits) (start : Nat) : List Row → Prop
  | [] => True
  | p :: ps => (wire xs start = true ↔ Agrees w input p.1) ∧
      Marks w input xs (start + stride w) ps

public theorem Marks.shift {w : Nat} {input xs : Bits} {start : Nat} {ps : List Row}
    (h : Marks w input xs start ps) (code : Code) :
    Marks w input (run xs code) (code.length + start) ps := by
  induction ps generalizing start with
  | nil => trivial
  | cons p ps ih =>
    rw [Marks] at h ⊢
    rw [wire_after, Nat.add_assoc]
    exact ⟨h.1, ih h.2⟩

@[expose] public def markers (w : Nat) : List Row → Code
  | [] => []
  | p :: ps => markers w ps ++ checkKey (stride w * ps.length) p.1 w

public theorem markers_length (w : Nat) (ps : List Row) :
    (markers w ps).length = stride w * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [markers, List.length_append, ih, check_length, List.length_cons, Nat.mul_succ]

public theorem markers_uses (w : Nat) (ps : List Row) :
    Uses (markers w ps) (stride w * ps.length + w + 2) := by
  induction ps with
  | nil => intro p h; cases h
  | cons p ps ih =>
    rw [markers, List.length_cons, Nat.mul_succ]
    exact (ih.weaken (by omega)).append (check_uses _ _ _)

public theorem markers_correct (w : Nat) (input : Bits) (ps : List Row) :
    Marks w input (gates input (markers w ps)) 0 ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    change Marks w input (run (false :: true :: input) (markers w (p :: ps))) 0 (p :: ps)
    rw [markers, run_append, Marks]
    constructor
    · apply check_correct
      · rw [← markers_length, ← Nat.add_zero (markers w ps).length, wire_after]
        rfl
      · intro i
        rw [← markers_length, Nat.add_assoc, wire_after, Nat.add_comm 2 i]
        rfl
    · have moved := ih.shift (checkKey (stride w * ps.length) p.1 w)
      rw [check_length, Nat.add_zero] at moved
      rw [Nat.zero_add]
      exact moved

@[expose] public def merge (enabled : Bool) (i : Nat) : Code :=
  [(0,0), if enabled then (i+1,i+1) else (0,1), (0,1)]

private theorem here (b : Bool) (xs : Bits) : wire (b :: xs) 0 = b := rfl
private theorem later (b : Bool) (xs : Bits) (i : Nat) : wire (b :: xs) (i+1) = wire xs i := rfl

private theorem merge_ok (enabled : Bool) (xs : Bits) (i : Nat) :
    wire (run xs (merge enabled i)) 0 = true ↔
      (wire xs i = true ∧ enabled = true) ∨ wire xs 0 = true := by
  cases enabled <;>
    simp only [merge, Bool.false_eq_true, ↓reduceIte, run, List.foldl_cons, List.foldl_nil,
      here, later] <;> cases wire xs i <;> cases wire xs 0 <;> decide

@[expose] public def selectBit (w base : Nat) (choose : Bytes → Bool) :
    Nat → List Row → Code
  | _, [] => [(base+1,base+1)]
  | start, p :: ps =>
    selectBit w base choose (start + stride w) ps ++
      merge (choose p.2) (stride ps.length + start)

public theorem select_length (w base : Nat) (choose : Bytes → Bool) (start : Nat)
    (ps : List Row) : (selectBit w base choose start ps).length = stride ps.length := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    rw [selectBit, List.length_append, ih, List.length_cons]
    change stride ps.length + 3 = stride (ps.length+1)
    unfold stride
    omega

public theorem select_uses (w base : Nat) (choose : Bytes → Bool) (start : Nat)
    (ps : List Row) (fit : start + stride w * ps.length ≤ base) :
    Uses (selectBit w base choose start ps) (base + stride ps.length) := by
  induction ps generalizing start with
  | nil =>
    intro p hp
    simp only [selectBit, List.mem_singleton] at hp
    subst p
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons p ps ih =>
    rw [List.length_cons, Nat.mul_succ] at fit
    rw [selectBit, List.length_cons]
    apply Uses.append ((ih (start + stride w) (by omega)).weaken (by unfold stride; omega))
    intro q hq
    simp only [merge, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> unfold stride <;>
      (first | omega | split <;> omega)

public theorem select_correct (w base : Nat) (choose : Bytes → Bool) (start : Nat)
    (ps : List Row) (input xs : Bits) (one : wire xs (base+1) = true)
    (h : Marks w input xs start ps) :
    wire (run xs (selectBit w base choose start ps)) 0 = true ↔
      ∃ p ∈ ps, Agrees w input p.1 ∧ choose p.2 = true := by
  induction ps generalizing start with
  | nil => simp [selectBit, run, here, one]
  | cons p ps ih =>
    rw [Marks] at h
    rw [selectBit, run_append, merge_ok, ih _ h.2,
        ← select_length w base choose (start + stride w) ps, wire_after, h.1]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

end TlsAuthentication.Foundations.Authority.Lookup
