module

public import TlsAuthentication.Foundations.DrawWindow
import all TlsAuthentication.Foundations.Lookup

/-! # Work charge for the projected detector, including every address -/

namespace TlsAuthentication.Foundations.Generator.Window
open Targets Circuit Spec.TlsConn Authority.Lookup

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {width start n : Nat} {xs : List Bytes}

@[expose] public def gatesUsed (n k : Nat) := stride (1+8*n)*k + stride k*1

@[expose] public def charge (width n k : Nat) :=
  1194 + addressCost (2*gatesUsed n k) (gatesUsed n k + width + 272)

private theorem bounded (width : Nat) (inside : start+n ≤ 32) :
    ∀ i ∈ indices width start n, i < width + 270 := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · omega
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hj
  omega

public theorem eligible_of_draws (draws : 1 ≤ q.draws)
    (inside : start+n ≤ 32) (fits : charge width n xs.length ≤ q.work) :
    Oracle.Eligible q.generator (detector (final width start n xs)) := by
  have len : (network (1+8*n) (rows xs) 0 1).length = gatesUsed n xs.length := by
    rw [network_length,rows,List.length_map]
    rfl
  have paid : indicesSize ((code width start n xs).flatMap fun g => [g.1,g.2]) ≤
      addressCost (2*gatesUsed n xs.length) (gatesUsed n xs.length + width + 272) := by
    apply cost_le
    · rw [operand_length,code,rewire_length,len]
    · intro i hi
      obtain ⟨p,mem,addr⟩ := List.mem_flatMap.mp hi
      have uses := rewire_uses (bounded width inside) 0 _ p mem
      rw [len,Nat.zero_add] at uses
      simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
      rcases addr with rfl | rfl <;> omega
  have zeros : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := rfl
  have empty : indicesSize [] = 3 := rfl
  have first := Oracle.CopyMove.size_le 1 (Probe.request 1)
  change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size ≤ 1145 at first
  have last : (final width start n xs).size ≤
      addressCost (2*gatesUsed n xs.length) (gatesUsed n xs.length + width + 272) + 49 := by
    simp only [final,Oracle.Instruction.size,Circuit.Round.size,zeros,empty,List.flatMap_nil]
    omega
  constructor
  · exact draws
  · simp only [Resources.generator,detector,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    unfold charge at fits
    omega

public theorem eligible (cost : Adequate d plan en q)
    (inside : start+n ≤ 32) (fits : charge width n xs.length ≤ q.work) :
    Oracle.Eligible q.generator (detector (final width start n xs)) :=
  eligible_of_draws (Nat.le_trans (by decide : 1 ≤ 4096) cost.draws) inside fits

public theorem cheaper (small : n ≤ 32) (width k : Nat) :
    charge width n k ≤ Match.budget 1 width k := by
  have le : gatesUsed n k ≤ Match.gatesNeeded k :=
    Nat.add_le_add_right (Nat.mul_le_mul_right k
      (show stride (1+8*n) ≤ stride 270 by unfold stride; omega)) (stride k*1)
  exact Nat.add_le_add_left (addressCost_mono (Nat.mul_le_mul_left 2 le)
    (Nat.add_le_add_right (Nat.add_le_add_right le _) _)) 1194

end TlsAuthentication.Foundations.Generator.Window
