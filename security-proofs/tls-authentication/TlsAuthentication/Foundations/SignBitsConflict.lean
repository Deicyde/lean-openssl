module

public import TlsAuthentication.Foundations.SignBitsMass

/-! # Adaptive tests on one required bit

A conflict survives a depth if every next read leaves one answer
with a surviving conflict. At depth zero there must be two real
executions requiring different values of this particular bit.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup


variable {A : Type} {input : A → Bits} {want : A → Bool} {care : A → Prop}
  {depth base : Nat}

@[expose] public def Conflict (input : A → Bits) (want : A → Bool) : Nat → (A → Prop) → Prop
  | 0, P => ∃ u v, P u ∧ P v ∧ want u ≠ want v
  | k+1, P => ∀ i, ∃ b, Conflict input want k (fun u => P u ∧ wire (input u) i = b)

public theorem conflict_iff : Conflict input want depth care ↔ ¬ Reads input want depth care := by
  induction depth generalizing care with
  | zero =>
    simp only [Conflict, Reads]
    constructor
    · rintro ⟨u,v,hu,hv,h⟩ eq
      exact h (eq u v hu hv)
    intro no
    apply Classical.byContradiction
    exact fun h => no (fun u v hu hv => Classical.byContradiction (fun e => h ⟨u,v,hu,hv,e⟩))
  | succ k ih => simp only [Conflict, Reads, ih, not_exists, Classical.not_forall]

public theorem fixed_bit (eq : ∀ u v, care u → care v → want u = want v) :
    Reads input want depth care := by
  induction depth generalizing care with
  | zero => exact eq
  | succ k ih => exact ⟨0,fun _ => ih (fun u v hu hv => eq u v hu.1 hv.1)⟩

public theorem Conflict.pair (hit : Conflict input want depth care) :
    ∃ u v, care u ∧ care v ∧ want u ≠ want v := by
  apply Classical.byContradiction
  intro no
  exact conflict_iff.mp hit (fixed_bit (fun u v hu hv =>
    Classical.byContradiction fun bad => no ⟨u,v,hu,hv,bad⟩))

/-- Any selection of wires determining the required answer, even one
specific to this output bit, exhibits at least depth + 2 different
patterns on the subset where this bit needs to be produced. -/
public theorem Conflict.many (hit : Conflict input want depth care)
    (pins : Nat → Nat)
    (det : ∀ u v, care u → care v → (wire (input u) ∘ pins) = (wire (input v) ∘ pins) → want u = want v) :
    ∃ xs : List A, xs.length = depth+2 ∧ (∀ u ∈ xs, care u) ∧
      xs.Pairwise (fun u v => (wire (input u) ∘ pins) ≠ (wire (input v) ∘ pins)) := by
  induction depth generalizing care with
  | zero =>
    obtain ⟨u,v,hu,hv,diff⟩ := hit.pair
    have ne := fun eq => diff (det u v hu hv eq)
    exact ⟨[u,v],rfl,by simp [hu,hv],
      List.pairwise_cons.mpr ⟨fun _ h => by
        obtain rfl := List.mem_singleton.mp h
        exact ne, by simp⟩⟩
  | succ k ih =>
    obtain ⟨u,v,hu,hv,diff⟩ := hit.pair
    have someIndex : ∃ j, wire (input u) (pins j) ≠ wire (input v) (pins j) := by
      apply Classical.byContradiction
      intro no
      exact diff (det u v hu hv (funext fun j => Classical.byContradiction fun h => no ⟨j,h⟩))
    obtain ⟨j,hj⟩ := someIndex
    obtain ⟨b,child⟩ := hit (pins j)
    obtain ⟨xs,len,all,distinct⟩ := ih child
      (fun x y hx hy => det x y hx.1 hy.1)
    have outside : ∃ x, care x ∧ wire (input x) (pins j) ≠ b := by
      by_cases e : wire (input u) (pins j) = b
      · exact ⟨v,hv,fun eq => hj (e.trans eq.symm)⟩
      exact ⟨u,hu,e⟩
    obtain ⟨x,hx,out⟩ := outside
    refine ⟨x::xs,by simp [len],?_,List.pairwise_cons.mpr ⟨?_,distinct⟩⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact hx
      exact (all t h).1
    intro t ht eq
    exact out ((congrFun eq j).trans (all t ht).2)

@[expose] public def Difficult (depth base : Nat) (input : A → Bits)
    (cols : List (Bit A)) : Prop :=
  ∀ c : Code, c.length ≤ base → ∃ f ∈ cols,
    Conflict (fun u => gates (input u) c) f.value depth f.check

public theorem difficult_iff {cols : List (Bit A)} :
    Difficult depth base input cols ↔ ¬ Testable depth base input cols := by
  constructor
  · rintro h ⟨c,hc,ok⟩
    obtain ⟨f,mem,bad⟩ := h c hc
    exact conflict_iff.mp bad (ok f mem)
  intro no c hc
  apply Classical.byContradiction
  intro never
  refine no ⟨c,hc,?_⟩
  intro f mem
  exact Classical.byContradiction fun h => never ⟨f,mem,conflict_iff.mpr h⟩

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
