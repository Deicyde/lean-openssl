module

public import TlsAuthentication.Foundations.SignPassiveRegister
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.SignWireCost

/-!
# Description bits of a complete passive replay instruction

Bound the exact game's variable-length encoding, including the selector,
rewired NANDs, tag, truncated directory address, two empty output lists
and empty second half. The bound requires no observations, only the
network syntax, width of the public prefix, and directory address width.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
open Targets Circuit Authority Authority.Exact

@[expose] public def charge (q : Resources) (width : Nat) (rs : Program) (r : Round) : Nat :=
  let count := gateCount rs r
  Lookup.addressCost (2*(count+1)) (count+width+1) +
    Lookup.addressCost 3 (count+2) +
    Lookup.addressCost (min (q.endpoint.log2+1) r.argument.length) (count+1) + 32

private theorem fixed (n : Nat) : Online.clip n (historyPins (n*n) []) =
    historyPins (n*n) [] := by
  simp only [Online.clip,historyPins,List.map_nil,List.append_nil,List.map_map]
  apply List.map_congr_left
  intro j mem
  have lt := List.mem_range.mp mem
  simp only [Function.comp_apply,ite_eq_left (by omega : j + 2 < n*n+2)]

private theorem operand_cost {code : Lookup.Code} {m : Nat}
    (bound : Lookup.Uses code m) (n : Nat) :
    indicesSize (Registers.operands (relocate (historyPins n []) 0 code)) ≤
      Lookup.addressCost (2*code.length) m := by
  obtain ⟨len,sum⟩ := Registers.gate_charges n [] 0 code
  have same : indicesSize (Registers.operands (relocate (historyPins n []) 0 code)) ≤
      indicesSize (Registers.operands code) := by
    rw [indicesSize,indicesSize,len]
    exact Nat.add_le_add_left sum _
  refine Nat.le_trans same (Lookup.cost_le _ _ _ (Lookup.operand_length code) ?_)
  intro i mem
  obtain ⟨pair,hp,idx⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp idx with rfl | right
  · exact (bound pair hp).1
  rw [List.mem_singleton.mp right]
  exact (bound pair hp).2

private theorem address_cost (n k : Nat) (xs : List Nat) (m : Nat)
    (bound : ∀ i ∈ xs, i ≤ m) :
    indicesSize (xs.map (atGate (historyPins n []) k)) ≤ Lookup.addressCost xs.length m := by
  apply Lookup.cost_le _ _ _ (List.length_map ..)
  intro i mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  exact Nat.le_trans (Registers.address_le n [] k j) (bound j hj)

public theorem paid (q : Resources) (width : Nat) (rs : Program) (r : Round) :
    (instruction q width rs r).size ≤ charge q width rs r := by
  let t := synth width rs r
  let c := gateCount rs r
  let u := Source.select t
  let o := Source.fields q t
  let extent := q.endpoint*q.endpoint
  have code : u.code.length = c+1 := by
    rw [show u.code = t.code ++ [(t.tag[1],t.tag[2])] from rfl,
      List.length_append,List.length_singleton,exact_count]
  have cost : indicesSize (Registers.operands (relocate (historyPins extent []) 0 u.code)) ≤
      Lookup.addressCost (2*(c+1)) (c+width+1) := by
    have h := operand_cost (selected width rs r) extent
    rw [show (Source.select (synth width rs r)).code.length = c+1 from code] at h
    exact h
  have tagCost := address_cost extent u.code.length o.tag.toList (c+2) (by
    intro j mem
    change j ∈ [0,t.code.length+2,t.code.length+2] at mem
    have count : t.code.length = c := exact_count _ _ _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega)
  rw [Vector.length_toList] at tagCost
  have argCost := address_cost extent u.code.length o.index (c+1) (by
    intro j mem
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp mem
    exact Nat.succ_le_succ (argument _ _ _ _ (List.mem_of_mem_take m)))
  have args : o.index.length = min (q.endpoint.log2+1) r.argument.length := by
    simp only [o,t,Source.fields,synth,List.length_map,List.length_take]
  rw [args] at argCost
  change (o.compile u (Online.clip q.endpoint (historyPins extent []))).size +
    Online.blank.size ≤ _
  rw [show Online.clip q.endpoint (historyPins extent []) = historyPins extent [] from fixed _]
  have empty : Online.blank.size = 26 := by decide +kernel
  simp only [Round.size,Registers.Outputs.compile,Vector.toList_map] at *
  change indicesSize (Registers.operands (relocate (historyPins extent []) 0 u.code)) +
    indicesSize (o.tag.toList.map (atGate (historyPins extent []) u.code.length)) +
    indicesSize (o.index.map (atGate (historyPins extent []) u.code.length)) +
    3 + 3 + _ ≤ _
  unfold charge
  dsimp only
  unfold c at *
  omega

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
