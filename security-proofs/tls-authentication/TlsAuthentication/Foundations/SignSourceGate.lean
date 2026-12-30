module

public import TlsAuthentication.Foundations.SignSourcePrefix
import all TlsAuthentication.Foundations.SignOnlineAddress
import all TlsAuthentication.Foundations.DrawCapacity

/-!
# Charging one extra gate at any subset of actual network positions

The selector gate consumes the two high tag wires already present in the
round. Its operand list expands by two entries, while packet outputs are
removed. This gives an additive ten-bit bound including the length code.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Circuit Online

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker}

private theorem two (n : Nat) : (natBits (n+2)).length ≤ (natBits n).length+4 := by
  have lt : n < 2^(n.log2+1) := Nat.lt_log2_self
  have bound : (n+2).log2 < n.log2 + 1 + 2 := by
    apply (Nat.log2_lt (by omega : n+2 ≠ 0)).mpr
    rw [Nat.pow_add]
    omega
  rw [Online.bits,Online.bits]
  omega

private theorem gate (xs : List Nat) (a b c : Nat) :
    indicesSize (xs ++ [b,c]) + indicesSize [0,0,0] ≤
      indicesSize xs + indicesSize [a,b,c] + 10 := by
  have hi := two xs.length
  have low := Generator.base a
  have cost : indicesSize [0,0,0] = 14 := by decide +kernel
  have tag : (natBits [a,b,c].length).length = 5 := by
    change (natBits 3).length = 5
    decide +kernel
  rw [cost,indicesSize,indicesSize,indicesSize,tag,List.length_append]
  simp only [List.length_cons,List.length_nil,List.map_append,List.map_cons,
    List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,show 0+1+1=2 by rfl]
  omega

public theorem select_size (r : Round) : (select r).size ≤ r.size+10 := by
  have cost := gate (r.code.flatMap fun g => [g.1,g.2]) r.tag[0] r.tag[1] r.tag[2]
  have idx := Generator.cost r.argument
  have cnt := Generator.cost r.count
  have pkt := Generator.cost (r.packet.flatMap Vector.toList)
  have empty : indicesSize [] = 3 := rfl
  rw [Round.size,Round.size,tag_bits r]
  simp only [select,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change _ + indicesSize [0,0,0] + indicesSize [] + indicesSize [] + indicesSize [] ≤ _
  omega

/-- The choice of selector slots is fixed before sampling. It has no
access to any oracle replies or to the actual branches. -/
@[expose] public def route (use : Nat → Bool) (start : Nat) (rs : Program) : Program :=
  (rs.zipIdx start).map (fun pair => if use pair.2 then select pair.1 else pair.1)

public theorem route_length (use : Nat → Bool) (start : Nat) (rs : Program) :
    (route use start rs).length = rs.length := by simp [route]

public theorem route_at (use : Nat → Bool) {rs : Program} {i : Nat} {r : Round}
    (hit : rs[i]? = some r) :
    (route use 0 rs)[i]? = some (if use i then select r else r) := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem?_eq_getElem (by rw [route_length]; exact h)]
  simp only [route,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]

private theorem route_price (use : Nat → Bool) (start : Nat) (rs : Program) :
    12 * size (route use start rs) ≤ 17 * size rs := by
  induction rs generalizing start with
  | nil => simp [route,size]
  | cons r rs ih =>
    have eq : route use start (r :: rs) =
        (if use start then select r else r) :: route use (start+1) rs := by
      simp only [route,List.zipIdx_cons,List.map_cons]
    rw [eq]
    change 12 * ((if use start then select r else r).size + size (route use (start+1) rs)) ≤
      17 * (r.size + size rs)
    have small := Generator.half r
    have cost := select_size r
    have tail := ih (start+1)
    split <;> omega

public theorem eligible (cost : Adequate d plan en q) (a : d.Attacker)
    (use : Nat → Bool) (f : Online.Schedule d.limits q) :
    Oracle.Eligible (q.limits d.limits.rounds) (f.program (route use 0 a.val)) := by
  have room : d.limits.work ≤ q.endpoint := by have := cost.size.network; omega
  have depth := a.property.1
  have net := a.property.2
  have extra := cost.depth
  have wide := cost.size.network
  apply f.eligible_program cost _ room (by rw [route_length]; exact depth)
  · intro r mem
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
    have hi := (List.getElem?_eq_some_iff.mp found).choose
    rw [route_length] at hi
    have cur := Online.round_size (List.getElem_mem hi)
    have bound := select_size a.val[i]
    have eq := Option.some.inj (found.symm.trans (route_at use (List.getElem?_eq_getElem hi)))
    rw [eq]
    split <;> omega
  have total := route_price use 0 a.val
  have avail := cost.simulation
  rw [Nat.mul_succ,Nat.mul_comm q.endpoint d.limits.rounds] at avail
  have used := Nat.mul_le_mul_right q.endpoint depth
  have slack := Nat.mul_le_mul_right q.endpoint extra
  rw [route_length]
  omega

end TlsAuthentication.Foundations.Signatures.Order.Source
