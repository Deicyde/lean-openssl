module

public import TlsAuthentication.Foundations.GenFullIndexCore
public import TlsAuthentication.Foundations.GenFullInitDraw
public import TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp

/-!
# Locating the single host row for a pair of offers

A positive first use is unchanged by appending receipts. When all draws
before the flight boundary are pure, the first host request, if any,
belongs to the second flight.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Recorder.Progress Spec.TlsConn

variable {env : Env} {g : Rng} {rs : List Receipt} {xs ys : List Reply}

attribute [local irreducible] Rng.draw

/-- A draw before the remaining suffix is pure or establishes the
postcondition excluding any further host read for that suffix. -/
@[expose] public def CopyStep (env : Env) (post : Rng → Nat → Prop) : Prop :=
  ∀ {g next : Rng} {src : RandomSource} {n : Nat} {bs : Bytes} {host : Spec.Answers}
    {start m : Recorder.Count} {left : Nat},
    Populated g → 0 < n ∧ n < 2^16 → left ≤ 2048 →
    (g.draw env src n).run.runFrom host start = (some (bs,next),m) →
      ((g.draw env src n).run = .pure (some (bs,next)) ∧ (post g (left+1) → post next left)) ∨
      (¬ post g (left+1) ∧ post next left)

public theorem firstUse_prefix (positive : 0 < firstUse env g rs) (rest : List Receipt) :
    firstUse env g (rs ++ rest) = firstUse env g rs := by
  induction rs generalizing g with
  | nil => rw [firstUse] at positive; omega
  | cons x rs ih =>
    rw [List.cons_append,firstUse,firstUse]
    split
    · rename_i answer next pure
      rw [firstUse,pure] at positive
      exact ih positive
    · rfl

private theorem firstUse_row (env : Env) (g : Rng) (k : Nat) (xs : List Reply) :
    firstUse env g (offerRow k xs) = 0 ∨ firstUse env g (offerRow k xs) = k := by
  induction xs generalizing g with
  | nil => exact .inl rfl
  | cons x xs ih =>
    change firstUse env g (⟨k,x.1.1,x.1.2,x.2⟩ :: offerRow k xs) = 0 ∨
      firstUse env g (⟨k,x.1.1,x.1.2,x.2⟩ :: offerRow k xs) = k
    rw [firstUse]
    split
    · exact ih _
    · exact .inr rfl

public theorem firstUse_offers
    (positive : 0 < firstUse env g (offerRow 1 xs ++ offerRow 2 ys)) :
    firstUse env g (offerRow 1 xs ++ offerRow 2 ys) =
      if firstUse env g (offerRow 1 xs) = 0 then 2 else 1 := by
  induction xs generalizing g with
  | nil =>
    change 0 < firstUse env g (offerRow 2 ys) at positive
    rcases firstUse_row env g 2 ys with empty | hit
    · omega
    exact hit
  | cons x xs ih =>
    let r : Receipt := ⟨1,x.1.1,x.1.2,x.2⟩
    change 0 < firstUse env g (r :: (offerRow 1 xs ++ offerRow 2 ys)) at positive
    change firstUse env g (r :: (offerRow 1 xs ++ offerRow 2 ys)) =
      if firstUse env g (r :: offerRow 1 xs) = 0 then 2 else 1
    rw [firstUse,firstUse]
    split
    · rename_i answer next pure
      rw [firstUse,pure] at positive
      exact ih positive
    · rfl

/-- The legal part numbers for the replay, independent of its random bytes. -/
public inductive CopyOrder (limit : Nat) : Nat → List Receipt → Prop where
  | nil {part} : CopyOrder limit part []
  | cons {part x xs} (positive : 0 < x.part) (order : part ≤ x.part) (bound : x.part ≤ limit)
      (tail : CopyOrder limit x.part xs) : CopyOrder limit part (x :: xs)

private theorem offer_order {limit i k : Nat} {rest : List Receipt}
    (pos : 0 < k) (bound : k ≤ limit) (asc : i ≤ k)
    (tail : ∀ j, j ≤ k → CopyOrder limit j rest) :
    CopyOrder limit i (offerRow k xs ++ rest) := by
  induction xs generalizing i with
  | nil => exact tail i asc
  | cons x xs ih => exact .cons pos asc bound (ih (Nat.le_refl _))

public theorem copy_order {limit : Nat} (bound : 2 ≤ limit) :
    CopyOrder limit 0 (offerRow 1 xs ++ offerRow 2 ys) := by
  refine offer_order (by decide) (by omega) (by decide) ?_
  intro i hi
  rw [← List.append_nil (offerRow 2 ys)]
  exact offer_order (by decide) bound (by omega) (fun _ _ => .nil)

public theorem offer_rows (xs ys : List Reply) :
    (offerRow 1 xs ++ offerRow 2 ys).map Receipt.event = (xs ++ ys).map event := by
  rw [List.map_append,List.map_append,offerRow,offerRow,List.map_map,List.map_map]
  rfl

end TlsAuthentication.Foundations.Generator.Machine
