module

public import TlsAuthentication.Foundations.SignatureOrder

/-!
# Matching two lists of signing tapes

For duplicate-free lists of valid tapes, a size comparison suffices for
a reindexing carrying every member of the first list into the second.
At each step a transposition extends the matching without disturbing
the tapes matched so far. The map acts on all valid tapes, including
those outside the two lists.
-/

namespace TlsAuthentication.Foundations.Signatures.TapeCount
open Targets Composition

variable {n w : Nat} {xs ys : List (List Bytes)}

private def swap (a b x : List Bytes) : List Bytes :=
  if x = a then b else if x = b then a else x

private theorem involution (a b x : List Bytes) : swap a b (swap a b x) = x := by
  by_cases same : a = b
  · subst b
    by_cases h : x = a <;> simp [swap,h]
  by_cases first : x = a
  · simp [swap,first,Ne.symm same]
  by_cases last : x = b
  · simp [swap,last,Ne.symm same]
  simp [swap,first,last]

private def extend (f : Reindex n w) (x y : List Bytes)
    (hx : Blocks n w x) (hy : Blocks n w y) : Reindex n w where
  apply t := swap (f.apply x) y (f.apply t)
  keeps t ht := by
    unfold swap
    split
    · exact hy
    split
    · exact f.keeps _ hx
    · exact f.keeps _ ht
  injective a b ha hb eq := by
    apply f.injective a b ha hb
    have twice := congrArg (swap (f.apply x) y) eq
    simpa only [involution] using twice

private theorem match_lists
    (left : xs.Nodup) (right : ys.Nodup)
    (lx : ∀ x ∈ xs, Blocks n w x) (ly : ∀ y ∈ ys, Blocks n w y)
    (size : xs.length ≤ ys.length) :
    ∃ f : Reindex n w, ∀ t ∈ xs, f.apply t ∈ ys := by
  induction xs generalizing ys with
  | nil => exact ⟨unchanged n w,by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      obtain ⟨nx,ndx⟩ := List.nodup_cons.mp left
      obtain ⟨ny,ndy⟩ := List.nodup_cons.mp right
      have hx := lx x List.mem_cons_self
      have hy := ly y List.mem_cons_self
      obtain ⟨f,hit⟩ := ih ndx ndy
        (fun _ h => lx _ (List.mem_cons_of_mem _ h))
        (fun _ h => ly _ (List.mem_cons_of_mem _ h)) (Nat.le_of_succ_le_succ size)
      refine ⟨extend f x y hx hy,?_⟩
      intro t ht
      have valid := lx _ ht
      rcases List.mem_cons.mp ht with rfl | mem
      · simp [extend,swap]
      have ne : f.apply t ≠ f.apply x := by
        intro eq
        exact nx (f.injective t x valid hx eq ▸ mem)
      have neq : f.apply t ≠ y := fun eq => ny (eq ▸ hit t mem)
      exact List.mem_cons_of_mem _ (by simpa only [extend,swap,ite_eq_right ne,ite_eq_right neq] using hit t mem)

private theorem image_nodup (f : Reindex n w) (nd : xs.Nodup)
    (valid : ∀ x ∈ xs, Blocks n w x) : (xs.map f.apply).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨nx,ndx⟩ := List.nodup_cons.mp nd
    have ok := fun y hy => valid y (List.mem_cons_of_mem x hy)
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih ndx ok⟩
    intro mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    exact nx (f.injective y x (ok y hy) (valid x List.mem_cons_self) eq ▸ hy)

public theorem reindex_iff
    (left : xs.Nodup) (right : ys.Nodup)
    (lx : ∀ x ∈ xs, Blocks n w x) (ly : ∀ y ∈ ys, Blocks n w y) :
    (∃ f : Reindex n w, ∀ t ∈ xs, f.apply t ∈ ys) ↔ xs.length ≤ ys.length := by
  refine ⟨?_,match_lists left right lx ly⟩
  rintro ⟨f,hit⟩
  have sub : xs.map f.apply ⊆ ys := by
    intro s mem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    exact hit t ht
  simpa only [List.length_map] using (image_nodup f left lx).length_le_of_subset sub

end TlsAuthentication.Foundations.Signatures.TapeCount
