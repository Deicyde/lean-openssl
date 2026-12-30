module

public import TlsAuthentication.Foundations.CaBinAnswer
import all TlsAuthentication.Foundations.CaBinCount

/-!
# A 921-position layout for fields of at least 32 bytes

The first five dyadic length classes occupy 8,930 positions and
contain only shorter fields. Remove precisely this fixed prefix of
the layout. Every remaining lookup keeps its original position
within the length class and sees the same list of raw fields.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Cut
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {i : Nat}

private def smallPositions :=
  (List.range 5).flatMap fun k => (List.range (binCount k)).map (fun j => (k,j))

private theorem small_length : smallPositions.length = 8930 := by
  simp [smallPositions,List.length_flatMap]
  decide +kernel

private theorem positions_split : ∃ rest, binPositions = smallPositions ++ rest := by
  rw [binPositions,show 14 = 5+9 from rfl,List.range_add,List.flatMap_append]
  exact ⟨_,rfl⟩

public theorem compact_cut (h : i < 8930) : binUpper (binAt i).1 < 32 := by
  obtain ⟨rest,split⟩ := positions_split
  have inside : i < smallPositions.length := by rwa [small_length]
  rw [binAt,split,List.getElem?_append_left inside,List.getElem?_eq_getElem inside,
    Option.getD_some]
  have member : smallPositions[i] ∈ smallPositions := List.getElem_mem inside
  obtain ⟨k,hk,look⟩ := List.mem_flatMap.mp member
  obtain ⟨j,_,eq⟩ := List.mem_map.mp look
  have low : k < 5 := List.mem_range.mp hk
  have bound : 2^(k+1) ≤ 2^5 := Nat.pow_le_pow_right (by decide) low
  rw [← eq]
  change 2^(k+1)-1 < 32
  omega

@[expose] public def compact (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d)
    (minimum : ∀ u body key, d.law.support u → Source d plan q a z u body key →
      ∀ raw ∈ rawFields body, 32 ≤ raw.length) : Layout d plan q a z where
  slots := 921
  width i := binUpper (binAt (i+8930)).1
  lookup fields i := binLocator fields (i+8930)
  short i := bin_short (i+8930)
  cover := by
    intro u body key hu src raw mem
    obtain ⟨size,pos⟩ := source_size env hu src
    obtain ⟨i,lt,read,_,hi⟩ := bin_locator size pos mem
    have lower := minimum u body key hu src raw mem
    have keep : 8930 ≤ i := Nat.le_of_not_gt (fun h => by
      have := compact_cut h
      omega)
    rw [bin_slots] at lt
    refine ⟨i-8930,by omega,?_⟩
    rw [Nat.sub_add_cancel keep]
    exact ⟨read,hi⟩

end TlsAuthentication.Foundations.Authority.Machine
