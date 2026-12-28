module

public import TlsAuthentication.Foundations.SignSynthesis
public import TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.LookupProject
import all TlsAuthentication.Foundations.ReplayTableKeys
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Targets.Adversary

/-!
# Counting the actual adaptive inputs of the selective signature reduction

Every reachable feed starts with a self-delimiting public input. Even after
merging keys identical on all zero-filled reads, a table that keeps a row
for each distinct feed still has at least one row per required public input.
This applies at every adaptive round, including the terminal instruction.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Synthesis
open Targets Targets.Recorder Composition Experiment Circuit Authority
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d} {i : Nat}

@[expose] public def Represents (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) (xs : List Bits) : Prop :=
  ∀ ω, d.law.support ω → Cell d plan (instrument actual) q a z ω →
    ∃ k ∈ xs, ReplayInput.Same (tape d plan q a z i ω) k

public theorem keys_represent (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) :
    Represents d plan q a z i (keys d plan q a z i) := by
  intro ω hw hit
  exact ⟨_,(Oracle.Packed.mem_keys _ _ _).mpr ⟨ω,hw,rfl,hit⟩,fun _ => rfl⟩

private theorem public_of_tapes (reg : Registered d en) {u v : Ω} (hu : d.law.support u)
    (hv : d.law.support v) (one : Cell d plan (instrument actual) q a z u)
    (two : Cell d plan (instrument actual) q a z v)
    (same : ReplayInput.Same (tape d plan q a z i u) (tape d plan q a z i v)) :
    d.publicInput u = d.publicInput v := by
  obtain ⟨x,ru,_⟩ := one.2.2
  obtain ⟨y,rv,_⟩ := two.2.2
  rw [tape_eq i one ru,tape_eq i two rv] at same
  exact (tape_input reg hu hv same).1

public theorem rows_le_representatives (reg : Registered d en) {xs : List Bits}
    (cover : Represents d plan q a z i xs) :
    (Signatures.rows d plan (instrument actual) q a z).length ≤ xs.length := by
  let relates := fun k ω => d.law.support ω ∧ Cell d plan (instrument actual) q a z ω ∧
    ReplayInput.Same (tape d plan q a z i ω) k
  let recover := fun k => if h : ∃ ω, relates k ω then initialBits (d.publicInput h.choose) else []
  have sub : ∀ ω, d.law.support ω → Cell d plan (instrument actual) q a z ω →
      initialBits (d.publicInput ω) ∈ xs.map recover := by
    intro ω hw hit
    obtain ⟨k,mem,same⟩ := cover ω hw hit
    have yes : ∃ u, relates k u := ⟨ω,hw,hit,same⟩
    obtain ⟨hu,one,reads⟩ := yes.choose_spec
    refine List.mem_map.mpr ⟨k,mem,?_⟩
    rw [show recover k = initialBits (d.publicInput yes.choose) by
      simp only [recover,dite_eq_left yes]]
    exact congrArg initialBits (public_of_tapes (i := i) reg hu hw one hit
      (fun j => (reads j).trans (same j).symm))
  have bound := ReplayTable.rowCount_le_cover d.law (fun ω => initialBits (d.publicInput ω))
    (fun ω _ => Cell d plan (instrument actual) q a z ω) (xs.map recover)
    (fun ω hw _ hit => sub ω hw hit)
  rw [List.length_map] at bound
  exact bound

public theorem rows_le_keys (reg : Registered d en) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) (i : Nat) :
    (Signatures.rows d plan (instrument actual) q a z).length ≤ (keys d plan q a z i).length :=
  rows_le_representatives reg (keys_represent _ _ _ _ _ _)

/-- The lower bound is on the actual serialized operands, before any
address-size upper estimates. It permits arbitrary projections and outputs. -/
public theorem projected_size (indices : List Nat) (out : Nat) (table : List Lookup.Row)
    (k : Nat) : table.length ≤ (Oracle.Packed.round k (Lookup.project indices out table)).size := by
  have count := ReplayTable.rows_le_gates indices.length out table.length
  rw [← Lookup.gate_count,← Lookup.rewire_length indices 0] at count
  have op := Nat.le_trans count (ReplayTable.operands _)
  unfold Round.size
  exact Nat.le_trans op (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans
    (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

public theorem rows_le_price (width out count : Nat) :
    count ≤ Oracle.Packed.price width out count := by
  let k := min width (count-1)
  let gates := Lookup.gateCount k out count
  have first : count ≤ 2 * gates := Nat.le_trans (ReplayTable.rows_le_gates _ _ _)
    (Nat.le_mul_of_pos_left _ (by decide))
  have charge := Nat.le_mul_of_pos_right (2 * gates) (ReplayTable.bits_pos (gates + width + 2))
  exact Nat.le_trans first (Nat.le_trans charge
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

public theorem rows_le_tableCost (xs : List Bits) (out : Bits → Oracle.Move) :
    xs.length ≤ tableCost xs out := by
  unfold tableCost Oracle.Packed.work
  exact Nat.le_trans (rows_le_price _ _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

end TlsAuthentication.Foundations.Signatures.Order.Synthesis
