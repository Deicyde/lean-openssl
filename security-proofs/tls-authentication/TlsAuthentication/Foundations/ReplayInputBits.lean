module

public import TlsAuthentication.Foundations.Enrollment

/-!
# Self-delimitation at the circuit wire interface

All statements allow arbitrary suffixes and the actual zero-filled wire
reads. Neither complete input lengths nor a length side channel are assumed.
-/

namespace TlsAuthentication.Foundations.ReplayInput
open Targets Targets.Circuit

/-- Circuit observation, including reads past the end of a tape. -/
@[expose] public def Same (a b : Bits) : Prop := ∀ i, wire a i = wire b i

/-- The field and the remaining wire observation are uniquely determined. -/
@[expose] public def Reads {α : Type} (code : α → Bits) : Prop :=
  ∀ {x y : α} {a b : Bits}, Same (code x ++ a) (code y ++ b) → x = y ∧ Same a b

private theorem cons {p q : Bool} {a b : Bits} (h : Same (p :: a) (q :: b)) :
    p = q ∧ Same a b := ⟨h 0, fun i => h (i + 1)⟩

private theorem fixed {xs ys a b : Bits} (len : xs.length = ys.length)
    (h : Same (xs ++ a) (ys ++ b)) : xs = ys ∧ Same a b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, h⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl, next⟩ := cons h
      obtain ⟨rfl, last⟩ := ih (Nat.succ.inj len) next
      exact ⟨rfl, last⟩

private theorem widths {m n : Nat} {a b : Bits}
    (h : Same (List.replicate m true ++ false :: a) (List.replicate n true ++ false :: b)) :
    m = n ∧ Same a b := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl, (cons h).2⟩
    | succ n =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append] at h
      exact Bool.false_ne_true (cons h).1 |>.elim
  | succ m ih =>
    cases n with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append] at h
      exact Bool.false_ne_true (cons h).1.symm |>.elim
    | succ n =>
      simp only [List.replicate_succ, List.cons_append] at h
      obtain ⟨rfl, tail⟩ := ih (cons h).2
      exact ⟨rfl, tail⟩

private theorem binary {x y n : Nat} {a b : Bits} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : Same ((List.range n).map x.testBit ++ a) ((List.range n).map y.testBit ++ b)) :
    x = y ∧ Same a b := by
  obtain ⟨eq, tail⟩ := fixed (by simp only [List.length_map]) h
  refine ⟨Nat.eq_of_testBit_eq ?_, tail⟩
  intro i
  by_cases hi : i < n
  · exact List.map_inj_left.mp eq i (List.mem_range.mpr hi)
  · have le := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

public theorem nat : Reads natBits := by
  intro x y a b h
  simp only [natBits, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨w, rest⟩ := widths h
  rw [← w] at rest
  exact binary Nat.lt_log2_self (by rw [w]; exact Nat.lt_log2_self) rest

public theorem word : Reads (fun x : UInt16 => natBits x.toNat) := by
  intro x y a b h
  obtain ⟨eq, tail⟩ := nat h
  exact ⟨UInt16.toNat_inj.mp eq, tail⟩

private theorem byte : Reads (fun x : UInt8 => (List.range 8).map x.toNat.testBit) := by
  intro x y a b h
  obtain ⟨eq, tail⟩ := binary x.toNat_lt y.toNat_lt h
  exact ⟨UInt8.toNat_inj.mp eq, tail⟩

variable {α β : Type} {f : α → Bits} {g : β → Bits}

public theorem vector (r : Reads f) : Reads (vectorBits f) := by
  intro xs ys a b h
  simp only [vectorBits, List.append_assoc] at h
  obtain ⟨len, next⟩ := nat h
  clear h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, next⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at next
      obtain ⟨rfl, tail⟩ := r next
      obtain ⟨rfl, last⟩ := ih (Nat.succ.inj len) tail
      exact ⟨rfl, last⟩

public theorem octetList : Reads octets := vector byte

public theorem option (r : Reads f) : Reads (fun x : Option α => match x with
    | none => [false]
    | some a => true :: f a) := by
  intro x y a b h
  cases x <;> cases y
  · exact ⟨rfl, (cons h).2⟩
  · exact Bool.false_ne_true (cons h).1 |>.elim
  · exact Bool.false_ne_true (cons h).1.symm |>.elim
  · obtain ⟨rfl, rest⟩ := r (cons h).2
    exact ⟨rfl, rest⟩

public theorem pair (rf : Reads f) (rg : Reads g) :
    Reads (fun p : α × β => f p.1 ++ g p.2) := by
  intro x y a b h
  simp only [List.append_assoc] at h
  obtain ⟨left, tail⟩ := rf h
  obtain ⟨right, rest⟩ := rg tail
  exact ⟨Prod.ext left right, rest⟩

/-- The unencoded fields of each row can be reconstructed separately. -/
public theorem rows {γ : Type} (r : Reads f) {l : β → α} {m : γ → α}
    {xs : List β} {ys : List γ} {a b : Bits}
    (h : Same (vectorBits (fun x => f (l x)) xs ++ a)
      (vectorBits (fun y => f (m y)) ys ++ b)) :
    xs.map l = ys.map m ∧ Same a b := by
  apply vector r
  simpa only [vectorBits, List.length_map, List.flatMap_map] using h

end TlsAuthentication.Foundations.ReplayInput
