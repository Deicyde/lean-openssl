module

public import TlsAuthentication.Foundations.CaExactWires

/-!
# Charging every relocated network operand at its encoded length

A chosen input reference can move forwards by up to 2^88 places, or
backwards arbitrarily far. Therefore even the shortest three-bit address
expands by a factor of at most 64. The existing depth and simulation
bounds suffice for this factor and the extraction overhead.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Circuit Lookup Extract

@[expose] public def Admissible (pins : List Nat) : Prop :=
  ∀ j p, pins[j]? = some p → p ≤ j + 2 + 2^88

private theorem bit_cost {i j : Nat} (h : j ≤ i + 2^88) :
    (natBits j).length ≤ 64 * (natBits i).length := by
  have bound : j.log2 ≤ i.log2 + 89 := by
    by_cases zero : j = 0
    · subst j; rw [show Nat.log2 0 = 0 by rfl]; omega
    by_cases small : i ≤ 2^88
    · have : j.log2 < 90 := (Nat.log2_lt zero).mpr (by omega)
      omega
    have high := (Nat.log2_lt (by omega : i ≠ 0)).mp (Nat.lt_succ_self _)
    have : j.log2 < i.log2 + 1 + 1 :=
      (Nat.log2_lt zero).mpr (by rw [Nat.pow_succ]; omega)
    omega
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    List.length_map,List.length_range]
  omega

private theorem cost {pins : List Nat} (ok : Admissible pins) (n i : Nat) :
    (natBits (atGate pins n i)).length ≤ 64 * (natBits i).length := by
  apply bit_cost
  rw [atGate]
  split
  · omega
  · cases eq : pins[i-(n+2)]? with
    | none => simp only [Option.getD_none]; omega
    | some p =>
      have := ok _ _ eq
      simp only [Option.getD_some]
      omega

private def Within (x y : List Nat) : Prop :=
  x.length = y.length ∧
    (x.map (fun i => (natBits i).length)).sum ≤ 64 * (y.map (fun i => (natBits i).length)).sum

private theorem combine {x y a b : List Nat} (h : Within x y) (k : Within a b) :
    Within (x ++ a) (y ++ b) := by
  unfold Within at *
  simp only [List.length_append,List.map_append,List.sum_append,Nat.mul_add]
  exact ⟨by rw [h.1,k.1],Nat.add_le_add h.2 k.2⟩

private theorem within_cost {x y : List Nat} (h : Within x y) :
    indicesSize x ≤ 64 * indicesSize y := by
  rw [indicesSize,indicesSize,h.1,Nat.mul_add]
  exact Nat.add_le_add (by omega) h.2

variable {pins : List Nat}

private theorem translate (ok : Admissible pins) (n : Nat) (is : List Nat) :
    Within (is.map (atGate pins n)) is := by
  induction is with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons i is ih =>
    rw [List.map_cons]
    exact combine (x := [atGate pins n i]) (y := [i])
      ⟨rfl, by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
        using cost ok n i⟩ ih

private def operands (code : Code) := code.flatMap (fun g => [g.1,g.2])

private theorem gates_cost (ok : Admissible pins) (n : Nat) (code : Code) :
    Within (operands (relocate pins n code)) (operands code) := by
  induction code generalizing n with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons g gs ih =>
    exact combine (translate ok n [g.1,g.2]) (ih (n+1))

private theorem packet_cost (ok : Admissible pins) (n : Nat) (vs : List (Vector Nat 8)) :
    Within ((vs.map (Vector.map (atGate pins n))).flatMap Vector.toList)
      (vs.flatMap Vector.toList) := by
  induction vs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons v vs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,Vector.toList_map]
    exact combine (translate ok n v.toList) ih

public theorem replay_size (ok : Admissible pins) (r : Round) :
    (replay pins r).size ≤ 64 * r.size := by
  have code := within_cost (gates_cost ok 0 r.code)
  have data := within_cost (packet_cost ok r.code.length r.packet)
  unfold replay Replay.size Round.size
  unfold operands at code
  simp only
  omega

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources}

/-- Applies to any round within the original network budget, regardless
of the number of distinct enrollments, outcomes, or supported keys. -/
public theorem affordable (env : Conditional.Environment d plan en q)
    (ok : Admissible pins) {r : Round} (small : r.size ≤ d.limits.work) :
    (replay pins r).size + 54 ≤ q.work := by
  have low := env.cost.size.network
  have steps := env.cost.depth
  have base := env.cost.traffic
  have total := Nat.le_trans (Nat.mul_le_mul_right 65
    (by omega : d.limits.work ≤ q.endpoint))
    (Nat.le_trans (Nat.mul_le_mul_left q.endpoint (by omega : 65 ≤ d.limits.rounds + 1))
      env.cost.simulation)
  have := replay_size ok r
  omega

end TlsAuthentication.Foundations.Authority.Exact
