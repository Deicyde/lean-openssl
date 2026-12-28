module

public import TlsAuthentication.Foundations.ReplayInput
public import TlsAuthentication.Foundations.ReplayTable
public import TlsAuthentication.Calibration

/-!
# Accounting for a full authority-input lookup table

The enrollment mass ceiling forces many different observations. The
particular lookup compiler allocates a row check for each entry, even
when their outputs agree. These are bounds for tables covering *all*
supported inputs. They give no lower bound for a partial relation, a
different implementation of the same function, or the abstract games.
-/

namespace TlsAuthentication.Foundations.Authority.ReplayTable
open Targets Circuit Composition
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {en : Enrollment Ω}

/-- Even a cover by zero-padded wire observations needs at least one
entry per unit of the enrollment dictionary bound. Unused entries and
duplicates are allowed. -/
public theorem authority_cover_size (reg : Registered d en) (h : RandomizedEnrollment d en)
    (xs : List Bits)
    (cover : ∀ ω, d.law.support ω → ∃ b ∈ xs, ReplayInput.Same (authorityInput d.game en.book ω) b) :
    2^128 ≤ xs.length := by
  let present := fun (b : Bits) (k : Key) => ∃ ω, d.law.support ω ∧
    ReplayInput.Same (authorityInput d.game en.book ω) b ∧ ServiceKeyPresent (d.publicInput ω) k
  have someKey (ω : Ω) (hw : d.law.support ω) : ∃ k, ServiceKeyPresent (d.publicInput ω) k := by
    obtain ⟨k, grant, mem, _, key, _⟩ := h.target ω hw
    exact ⟨k, grant, mem, key⟩
  obtain ⟨ω₀, hw₀⟩ := d.law.exists_support
  let key := fun b => if yes : ∃ k, present b k then Classical.choose yes
    else Classical.choose (someKey ω₀ hw₀)
  have covers (ω : Ω) (hw : d.law.support ω) :
      ∃ k ∈ xs.map key, ServiceKeyPresent (d.publicInput ω) k := by
    obtain ⟨b, hb, same⟩ := cover ω hw
    obtain ⟨k, used⟩ := someKey ω hw
    have hit : ∃ k, present b k := ⟨k, ω, hw, same, used⟩
    refine ⟨key b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    have picked : present b (key b) := by
      rw [show key b = Classical.choose hit by simp only [key, dite_eq_left hit]]
      exact Classical.choose_spec hit
    obtain ⟨v, hv, eq, member⟩ := picked
    have pub := (reg.replay_input hw hv (fun i => (same i).trans (eq i).symm)).1
    rw [pub]
    exact member
  simpa only [List.length_map] using h.covering_size (xs.map key) covers

/-- Counting each literal input encoding also satisfies this lower bound. -/
public theorem authority_input_count (reg : Registered d en) (h : RandomizedEnrollment d en) :
    2^128 ≤ inputCount d.law (authorityInput d.game en.book) := by
  apply authority_cover_size reg h (rowKeys d.law (authorityInput d.game en.book) (fun _ _ => True))
  intro ω hw
  exact ⟨_, (mem_rowKeys _ _ _ _).mpr ⟨ω, hw, rfl, [], trivial⟩, fun _ => rfl⟩

private theorem rows_le_gates (width out count : Nat) :
    count ≤ Lookup.gateCount width out count := by
  unfold Lookup.gateCount
  exact Nat.le_trans (Nat.le_mul_of_pos_left count (show 0 < Lookup.stride width from Nat.succ_pos _))
    (Nat.le_add_right _ _)

private theorem bits_pos (n : Nat) : 0 < (natBits n).length := by
  simp only [natBits, List.length_append, List.length_cons, List.length_nil]
  omega

/-- A minimal accounting bound that does not need to evaluate the
large operands of the compiler's budget expression. -/
public theorem rows_le_budget (width out count : Nat) :
    count ≤ Lookup.budget width out count := by
  let gates := Lookup.gateCount width out count
  have first : count ≤ 2 * gates :=
    Nat.le_trans (rows_le_gates _ _ _) (Nat.le_mul_of_pos_left _ (by decide))
  have charge := Nat.le_mul_of_pos_right (2 * gates) (bits_pos (gates + width + 2))
  exact Nat.le_trans first (Nat.le_trans charge
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

/-- The budget of the generic all-input construction exceeds the work
reserved for one player in the calibration. -/
public theorem authority_budget_exceeds (reg : Registered d en) (h : RandomizedEnrollment d en)
    (width out : Nat) :
    Calibration.resources.work <
      Lookup.budget width out (inputCount d.law (authorityInput d.game en.book)) :=
  Nat.lt_of_lt_of_le (show Calibration.resources.work < 2^128 by decide)
    (Nat.le_trans (authority_input_count reg h) (rows_le_budget _ _ _))

private theorem operands (code : List (Nat × Nat)) :
    code.length ≤ indicesSize (code.flatMap fun p => [p.1, p.2]) := by
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  induction code with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons]
    have h := bits_pos p.1
    omega

/-- The same obstruction applies to the actual charged terminal
description, independent of the numerical slack in Lookup.budget. -/
public theorem rows_le_work (width out : Nat) (table : List Lookup.Row) (offset : Nat) :
    table.length ≤ (Lookup.compile width out table).work offset := by
  have count := rows_le_gates width out table.length
  rw [← Lookup.gate_count] at count
  have op := Nat.le_trans count (operands _)
  unfold Extract.Replay.work
  exact Nat.le_trans op (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

/-- A full table checked by the explicit lookup compiler cannot be an
eligible calibrated authority player, even if rows are shared by inputs
that differ only by zero padding. -/
public theorem full_table_ineligible (reg : Registered d en) (h : RandomizedEnrollment d en)
    (width out : Nat) (table : List Lookup.Row) (offset : Nat)
    (cover : ∀ ω, d.law.support ω → ∃ p ∈ table,
      ReplayInput.Same (authorityInput d.game en.book ω) p.1) :
    ¬ Oracle.Eligible (Calibration.resources.limits 0)
      ((Lookup.compile width out table).player offset) := by
  have lower := authority_cover_size reg h (table.map Prod.fst) (by
    intro ω hw
    obtain ⟨p, hp, same⟩ := cover ω hw
    exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, same⟩)
  rw [List.length_map] at lower
  intro ok
  have terminal : ((Lookup.compile width out table).player offset).final.size ≤
      Calibration.resources.work :=
    Nat.le_trans (Nat.le_add_left _ _) ok.2
  rw [Extract.Replay.final_size] at terminal
  have small := Nat.le_trans lower (Nat.le_trans (rows_le_work width out table offset) terminal)
  exact Nat.not_le_of_lt (by decide : Calibration.resources.work < 2^128) small

end TlsAuthentication.Foundations.Authority.ReplayTable
