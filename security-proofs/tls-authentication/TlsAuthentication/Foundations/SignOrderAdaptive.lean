module

public import TlsAuthentication.Foundations.SignOrder

/-!
# Reading signing randomness in an adaptive slot order

A scheduler sees the identifiers and tapes revealed so far. It does not
see unread tape values. Each selected slot is removed from the remaining
list. When the scheduler stops, the unconsumed tapes retain their order.
An invalid identifier selects the first remaining slot.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets

namespace ScheduleTapes

/-- The next slot is determined by history and the remaining labels. -/
@[expose] public def pick (slot : Option Nat) (ids : List Nat) : Option (Nat × Nat) := do
  let requested ← slot
  let i := if requested ∈ ids then ids.idxOf requested else 0
  let actual ← ids[i]?
  return (i, actual)

public theorem pick_present {id : Nat} {ids : List Nat} (mem : id ∈ ids) :
    pick (some id) ids = some (ids.idxOf id, id) := by
  have inside := List.idxOf_lt_length_iff.mpr mem
  simp only [pick, Option.bind_eq_bind, Option.bind_some, ite_eq_left mem,
    List.getElem?_eq_getElem inside, List.getElem_idxOf inside]
  rfl

/-- The private unused list is supplied only to the reader. The
scheduler receives the previously revealed prefix in chronological order. -/
@[expose] public def read (select : List (Nat × Bytes) → Option Nat) :
    Nat → List (Nat × Bytes) → List Nat → List Bytes → List Bytes
  | 0, _, _, xs => xs
  | n+1, seen, ids, xs =>
    match pick (select seen) ids with
    | none => xs
    | some (i, id) =>
      match xs[i]? with
      | none => xs
      | some block => block :: read select n (seen ++ [(id, block)]) (ids.eraseIdx i) (xs.eraseIdx i)

/-- An available requested slot is read exactly. The next decision
gets that single new value and the selected position is removed. -/
public theorem read_step {select : List (Nat × Bytes) → Option Nat}
    {n id : Nat} {seen : List (Nat × Bytes)} {ids : List Nat} {xs : List Bytes}
    {block : Bytes} (choice : select seen = some id) (free : id ∈ ids)
    (value : xs[ids.idxOf id]? = some block) :
    read select (n+1) seen ids xs =
      block :: read select n (seen ++ [(id, block)]) (ids.eraseIdx (ids.idxOf id))
        (xs.eraseIdx (ids.idxOf id)) := by
  rw [read, choice, pick_present free]
  dsimp only
  rw [value]

public theorem read_stop {select : List (Nat × Bytes) → Option Nat}
    {n : Nat} {seen : List (Nat × Bytes)} {ids : List Nat} {xs : List Bytes}
    (stop : select seen = none) : read select n seen ids xs = xs := by
  cases n with
  | zero => rfl
  | succ n => rw [read, stop]; rfl

variable {α : Type} {i : Nat} {x : α} {xs ys : List α}

private theorem remove_perm (present : xs[i]? = some x) : (x :: xs.eraseIdx i).Perm xs := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have eq : y = x := Option.some.inj present
      subst y
      exact List.Perm.refl _
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rw [List.eraseIdx_cons_succ]
      exact (List.Perm.swap _ _ _).trans (.cons y (ih present))

private theorem remove_injective (left : xs[i]? = some x) (right : ys[i]? = some x)
    (remaining : xs.eraseIdx i = ys.eraseIdx i) : xs = ys := by
  induction i generalizing xs ys with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a as =>
      cases ys with
      | nil => contradiction
      | cons b bs =>
        exact (List.cons.injEq ..).mpr ⟨Option.some.inj (left.trans right.symm), remaining⟩
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons a as =>
      cases ys with
      | nil => contradiction
      | cons b bs =>
        rw [List.eraseIdx_cons_succ, List.eraseIdx_cons_succ] at remaining
        obtain ⟨rfl, rest⟩ := List.cons.inj remaining
        exact congrArg (List.cons _) (ih left right rest)

variable (select : List (Nat × Bytes) → Option Nat)

/-- No block is discarded or duplicated, regardless of the ordering choices. -/
public theorem perm (n : Nat) (seen : List (Nat × Bytes)) (ids : List Nat) (xs : List Bytes) :
    (read select n seen ids xs).Perm xs := by
  induction n generalizing seen ids xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [read]
    split
    · exact List.Perm.refl _
    split
    · exact List.Perm.refl _
    rename_i block here
    exact (List.Perm.cons block (ih _ _ _)).trans (remove_perm here)

/-- Two matching outputs force the scheduler down identical branches
before the induction compares the remaining tapes. -/
public theorem injective (n : Nat) (seen : List (Nat × Bytes)) (ids : List Nat)
    {xs ys : List Bytes} (eq : read select n seen ids xs = read select n seen ids ys) : xs = ys := by
  induction n generalizing seen ids xs ys with
  | zero => exact eq
  | succ n ih =>
    have len : xs.length = ys.length :=
      (perm select _ _ _ _).length_eq.symm.trans
        ((congrArg List.length eq).trans (perm select _ _ _ _).length_eq)
    rw [read, read] at eq
    cases p : pick (select seen) ids with
    | none => rw [p] at eq; exact eq
    | some pair =>
      obtain ⟨i, id⟩ := pair
      rw [p] at eq
      dsimp only at eq
      by_cases has : i < xs.length
      · have other := Nat.lt_of_lt_of_eq has len
        rw [List.getElem?_eq_getElem has, List.getElem?_eq_getElem other] at eq
        obtain ⟨head, tail⟩ := List.cons.inj eq
        rw [head] at tail
        exact remove_injective ((List.getElem?_eq_getElem has).trans (congrArg some head))
          (List.getElem?_eq_getElem other) (ih _ _ tail)
      · have outside := Nat.le_of_not_lt has
        rw [List.getElem?_eq_none outside, List.getElem?_eq_none (by omega : ys.length ≤ i)] at eq
        exact eq

end ScheduleTapes

/-- A scheduler that can stop early. In particular it can stop after all
actual signing requests in a finite interaction have been processed. -/
@[expose] public def scheduledOrder (n width : Nat) (select : List (Nat × Bytes) → Option Nat) :
    Reindex n width where
  apply := ScheduleTapes.read select n [] (List.range n)
  keeps := by
    intro xs h
    have perm := ScheduleTapes.perm select n [] (List.range n) xs
    exact ⟨perm.length_eq.trans h.1, fun x hx => h.2 _ (perm.mem_iff.mp hx)⟩
  injective := fun _ _ _ _ => ScheduleTapes.injective select _ _ _

/-- Request one fresh slot at each step, with a total selection policy. -/
@[expose] public def adaptiveOrder (n width : Nat) (select : List (Nat × Bytes) → Nat) :
    Reindex n width := scheduledOrder n width (fun history => some (select history))

/-- Replacing slot-indexed tapes by an adaptive traversal preserves the
joint law of independent advice, enrollment and all ordered signing blocks. -/
public theorem scheduled_law {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
    {en : Enrollment Ω} (coins : IndependentCoins d plan en)
    (select : Advice d → Bytes → List (Nat × Bytes) → Option Nat)
    (P : Advice d → Bytes → List Bytes → Prop) :
    d.law.probability (fun ω => P (advice d plan ω) (en.seed ω)
      (ScheduleTapes.read (select (advice d plan ω) (en.seed ω)) plan.slots []
        (List.range plan.slots) (signingTapes d plan ω))) =
      d.law.probability (fun ω => P (advice d plan ω) (en.seed ω) (signingTapes d plan ω)) :=
  reorder coins (fun z seed => scheduledOrder _ _ (select z seed)) P

end TlsAuthentication.Foundations.Signatures
