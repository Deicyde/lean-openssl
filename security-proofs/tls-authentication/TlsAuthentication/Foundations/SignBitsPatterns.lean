module

public import TlsAuthentication.Foundations.SignBitsBranch

/-! # Compiling from local projections

For each output bit choose an arbitrary family of wires from that round.
The family can be long if it has a small number of observed patterns.
Alternatively use a fixed small set of wires, with unrestricted patterns.
Both methods can be used in the same instruction.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

open Composition Experiment Targets.Recorder
variable {A : Type} {row : A → Supported d plan q a z} {ε : Rat} {flag : Bool}

variable {src : A → Bits} {f : Bit A}

@[expose] public def Sparse (src : A → Bits) (f : Bit A) (depth : Nat) : Prop :=
  ∃ (pins : Nat → Nat) (patterns : List (Nat → Bool)), patterns.length ≤ depth+1 ∧
    (∀ u, f.check u → wire (src u) ∘ pins ∈ patterns) ∧
    ∀ u v, f.check u → f.check v →
      wire (src u) ∘ pins = wire (src v) ∘ pins → f.value u = f.value v

public theorem Sparse.read (h : Sparse src f depth) : Reads src f.value depth f.check := by
  obtain ⟨pins,patterns,bound,all,det⟩ := h
  apply Classical.byContradiction
  intro no
  obtain ⟨rows,len,care,distinct⟩ := (conflict_iff.mpr no).many pins det
  have nd : (rows.map (fun u => wire (src u) ∘ pins)).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr distinct)
  have le := nd.length_le_of_subset (l₂ := patterns) (by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact all u (care u hu))
  rw [List.length_map] at le
  omega

@[expose] public def Depends (src : A → Bits) (f : Bit A) (depth : Nat) : Prop :=
  ∃ pins : List Nat, pins.length ≤ depth ∧
    ∀ u v, f.check u → f.check v →
      (∀ i ∈ pins, wire (src u) i = wire (src v) i) → f.value u = f.value v

private theorem by_list {care : A → Prop} {value : A → Bool}
    (pins : List Nat) (bound : pins.length ≤ depth)
    (det : ∀ u v, care u → care v →
      (∀ i ∈ pins, wire (src u) i = wire (src v) i) → value u = value v) :
    Reads src value depth care := by
  induction pins generalizing depth care with
  | nil => exact fixed_bit (fun u v hu hv => det u v hu hv (fun _ h => by cases h))
  | cons i pins ih =>
    cases depth with
    | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
    | succ k =>
      refine ⟨i,fun b => ih (Nat.le_of_succ_le_succ bound) ?_⟩
      intro u v hu hv agree
      apply det u v hu.1 hv.1
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact hu.2.trans hv.2.symm
      exact agree j h

public theorem Depends.read (h : Depends src f depth) : Reads src f.value depth f.check := by
  obtain ⟨is,bound,det⟩ := h
  exact by_list is bound det

/-- Different columns may use either proof, after an arbitrary shared
network whose gate count is charged once. -/
@[expose] public def Local (depth base : Nat) (src : A → Bits) (cols : List (Bit A)) : Prop :=
  ∃ c : Code, c.length ≤ base ∧ ∀ f ∈ cols,
    let available := fun u => gates (src u) c
    Depends available f depth ∨ Sparse available f depth

public theorem Local.testable {cols : List (Bit A)} (ok : Local depth base src cols) :
    Testable depth base src cols := by
  obtain ⟨c,hc,each⟩ := ok
  refine ⟨c,hc,?_⟩
  intro f hf
  exact (each f hf).elim Depends.read Sparse.read

@[expose] public def LocalFields (row : A → Supported d plan q a z)
    (depth base width : Nat) : Prop :=
  (∀ i, Relevant row i →
    Local depth base (live i ∘ row) (control q (needed i ∘ row))) ∧
  Local depth base (live a.val.length ∘ row) (right width (needed a.val.length ∘ row))

public theorem LocalFields.bound (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (budget : Paid d.limits q depth base width) (small : LengthBound d plan q width)
    (ok : LocalFields row depth base width) : d.law.probability (Projects en row) ≤ ε := by
  apply Rat.not_lt.mp
  intro bad
  rcases obstruction env game budget small bad with ⟨i,hi,h⟩ | h
  · exact difficult_iff.mp h (ok.1 i hi).testable
  exact difficult_iff.mp h ok.2.testable

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
