module

public import TlsAuthentication.Foundations.SignPassiveCount
import all TlsAuthentication.Foundations.Lookup

/-!
# Exact NAND count and address range for the synthesized network round

The comparison includes duplicated register expressions and both
address shifts in the NAND compiler. A source can refer to either
constant or to any position of the original public prefix.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
open Targets Circuit Authority Signal

variable {w n : Nat} {e : Signal}

public theorem emit_length (e : Signal) (offset : Nat) :
    (emit offset e).length = mass e := by
  induction e generalizing offset with
  | source => rfl
  | nand a b ihA ihB =>
    simp only [emit,List.length_append,List.length_cons,List.length_nil,ihA,ihB,mass]

private theorem emit_range (width : within w e) (offset : Nat) :
    Lookup.Uses (emit offset e) (offset + mass e + w + 1) := by
  induction e generalizing offset with
  | source i =>
    rw [within] at width
    intro pair mem
    simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp only [mass] <;> omega
  | nand a b ihA ihB =>
    rw [within] at width
    rw [emit,mass]
    rw [emit_length,emit_length]
    apply Lookup.Uses.append
    · apply Lookup.Uses.append
      · exact (ihA width.1 offset).weaken (by omega)
      · exact (ihB width.2 _).weaken (by omega)
    intro pair mem
    rw [List.mem_singleton.mp mem]
    exact ⟨by omega,by omega⟩

public theorem bundle_length {signals : Nat → Signal} {cost : Nat → Nat}
    (ok : ∀ j, Rated w (signals j) (cost j)) (js : List Nat) :
    (bundle signals js).length = (js.map cost).sum := by
  induction js with
  | nil => rfl
  | cons i is ih =>
    rw [bundle,List.length_append,emit_length,(ok i).1,ih,List.map_cons,List.sum_cons,
      Nat.add_comm]

private theorem bundle_range {signals : Nat → Signal} {cost : Nat → Nat}
    (ok : ∀ j, Rated w (signals j) (cost j)) (js : List Nat) :
    Lookup.Uses (bundle signals js) ((bundle signals js).length + w + 1) := by
  induction js with
  | nil => intro p hp; contradiction
  | cons j js ih =>
    rw [bundle,List.length_append,emit_length]
    exact Lookup.Uses.append (ih.weaken (by omega)) (emit_range (ok j).2 _)

private theorem output (signals : Nat → Signal) (js : List Nat) (j : Nat) :
    address signals js j ≤ (bundle signals js).length := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [address,bundle,List.length_append]
    split <;> omega

public theorem exact_count (width : Nat) (rs : Program) (r : Round) :
    (synth width rs r).code.length = gateCount rs r :=
  bundle_length (column_rated width rs r) _

public theorem operands (width : Nat) (rs : Program) (r : Round) :
    Lookup.Uses (synth width rs r).code (gateCount rs r + width + 1) := by
  rw [← exact_count width]
  exact bundle_range (column_rated width rs r) _

public theorem tag (width : Nat) (rs : Program) (r : Round) (j : Nat) (hj : j < 3) :
    (synth width rs r).tag[j] ≤ gateCount rs r := by
  rw [← exact_count width]
  simp only [synth,Vector.getElem_map]
  exact output _ _ _

public theorem argument (width : Nat) (rs : Program) (r : Round) :
    ∀ j ∈ (synth width rs r).argument, j ≤ gateCount rs r := by
  rw [← exact_count width]
  intro j mem
  simp only [synth] at mem ⊢
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact output _ _ _

public theorem selected (width : Nat) (rs : Program) (r : Round) :
    Lookup.Uses (Source.select (synth width rs r)).code (gateCount rs r + width + 1) := by
  apply Lookup.Uses.append (operands width rs r)
  intro pair mem
  rw [List.mem_singleton.mp mem]
  have b := tag width rs r 1 (by decide)
  have c := tag width rs r 2 (by decide)
  exact ⟨by omega,by omega⟩

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
