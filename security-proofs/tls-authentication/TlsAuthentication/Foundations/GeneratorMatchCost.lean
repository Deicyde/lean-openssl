module

public import TlsAuthentication.Foundations.GeneratorMatchWire
import all TlsAuthentication.Foundations.Lookup

/-!
# Cost of testing a fixed list of 32-byte replies

The address of every NAND operand is charged, including reads through
the original auxiliary input. A singleton target already fits the
declared endpoint and simulation bounds.
-/

namespace TlsAuthentication.Foundations.Generator.Match
open Targets Circuit Spec.TlsConn Authority.Lookup

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {k width : Nat} {targets : List Bytes}

@[expose] public def gatesNeeded (n : Nat) : Nat := stride 270 * n + stride n * 1

@[expose] public def budget (k width n : Nat) : Nat :=
  5*k + 1189 + addressCost (2*gatesNeeded n) (gatesNeeded n + width + 272)

private theorem bounded (width : Nat) :
    ∀ i ∈ positions width, i < width + 270 := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact Nat.add_lt_add_left (List.mem_range.mp hj) _

private theorem cost_final (width : Nat) (targets : List Bytes) :
    (final width targets).size ≤
      addressCost (2*gatesNeeded targets.length) (gatesNeeded targets.length + width + 272) + 49 := by
  have len : (network 270 (rows targets) 0 1).length = gatesNeeded targets.length := by
    rw [network_length, rows, List.length_map]
    rfl
  have paid : indicesSize ((code width targets).flatMap fun g => [g.1,g.2]) ≤
      addressCost (2*gatesNeeded targets.length) (gatesNeeded targets.length + width + 272) := by
    apply cost_le
    · rw [operand_length, code, rewire_length, len]
    · intro i hi
      obtain ⟨p, mem, addr⟩ := List.mem_flatMap.mp hi
      have uses := rewire_uses (bounded width) 0 (network 270 (rows targets) 0 1) p mem
      rw [len, Nat.zero_add] at uses
      simp only [List.mem_cons, List.not_mem_nil, or_false] at addr
      rcases addr with rfl | rfl <;> omega
  have zeros : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := rfl
  have empty : indicesSize [] = 3 := rfl
  simp only [final, Oracle.Instruction.size, Circuit.Round.size, zeros, empty, List.flatMap_nil]
  omega

public theorem cost_bound (k width : Nat) (targets : List Bytes) :
    ((player k width targets).queries.map Oracle.Instruction.size).sum +
      (player k width targets).final.size ≤ budget k width targets.length := by
  have first := Oracle.CopyMove.size_le k (Probe.request k)
  change (Oracle.CopyMove.instruction k (Probe.request k)).size ≤ 5*k + 31*(32+0) + 148 at first
  have last := cost_final width targets
  simp only [player, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, budget]
  omega

public theorem eligible (cost : Adequate d plan en q)
    (work : budget k width targets.length ≤ q.work) :
    Oracle.Eligible q.generator (player k width targets) := by
  constructor
  · change 1 ≤ q.draws
    have := cost.draws
    omega
  · exact Nat.le_trans (cost_bound k width targets) work

public theorem budget_mono {a b n m : Nat} (hk : a ≤ b) (hw : k ≤ width) (hn : n ≤ m) :
    budget a k n ≤ budget b width m := by
  have gates : gatesNeeded n ≤ gatesNeeded m :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hn)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) _))
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hk) _)
    (addressCost_mono (Nat.mul_le_mul_left 2 gates) (Nat.add_le_add_right (Nat.add_le_add gates hw) _))

public theorem singleton_fits (cost : Adequate d plan en q) (within : k ≤ d.limits.rounds)
    (size : width ≤ 10*q.endpoint + 3) : budget k width 1 ≤ q.work := by
  have floor := cost.traffic
  have network := cost.size.network
  have paid : q.endpoint * 65 ≤ q.work :=
    Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth))
      cost.simulation
  have log : (815 + width + 272).log2 < q.endpoint / 256 + 16 := by
    apply (Nat.log2_lt (by omega : 815 + width + 272 ≠ 0)).mpr
    rw [Nat.pow_add]
    have := Nat.lt_two_pow_self (n := q.endpoint / 256)
    omega
  have wireWidth : (natBits (815 + width + 272)).length ≤ 2*(q.endpoint / 256 + 16)+3 := by
    simp only [natBits, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    omega
  change 5*k + 1189 + (23 + 1630 * (natBits (815 + width + 272)).length) ≤ q.work
  omega

public theorem eligible_singleton (cost : Adequate d plan en q) (within : k ≤ d.limits.rounds)
    (size : width ≤ 10*q.endpoint + 3) (target : Bytes) :
    Oracle.Eligible q.generator (player k width [target]) :=
  eligible cost (singleton_fits cost within size)

end TlsAuthentication.Foundations.Generator.Match
