module

public import TlsAuthentication.Foundations.CaSynthesisJoin
import all TlsAuthentication.Foundations.CaSynthesisJoin
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.LookupProject
import all TlsAuthentication.Foundations.Extract

/-! # Accounting for the relocated circuit and all packet addresses -/

namespace TlsAuthentication.Foundations.Authority.Columns
open Targets Circuit Lookup Extract

public structure Bounds (r : Replay) (width out count : Nat) : Prop where
  gates : r.code.length ≤ count
  bytes : r.packet.length = out
  uses : Uses r.code (count + width + 2)
  outputs : ∀ v ∈ r.packet, ∀ i ∈ v.toList, i ≤ count + width + 2

variable {l r : Replay} {w n m a b : Nat}

public theorem Bounds.joined (h : Bounds l w n a) (k : Bounds r w m b) :
    Bounds (join l r) w (n+m) (a+b) := by
  have ha := h.gates
  have hb := k.gates
  constructor
  · simp only [join,List.length_append,shifted]
    omega
  · simp only [join,List.length_append,List.length_map,h.bytes,k.bytes]
  · exact h.uses.weaken (by omega) |>.append
      ((shifted_uses k.uses l.code.length 0).weaken (by omega))
  · intro v hv i hi
    rcases List.mem_append.mp hv with left | right
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp left
      rw [Vector.toList_map] at hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := h.outputs _ hu _ hj
      omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp right
      rw [Vector.toList_map] at hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := k.outputs _ hu _ hj
      exact Nat.le_trans (move_bound _ _ _) (by omega)

@[expose] public def price (width out count : Nat) : Nat :=
  addressCost (2*count) (count+width+2) + addressCost (8*out) (count+width+2) + 54

public theorem Bounds.price_le (h : Bounds r w n a) :
    r.size + 54 ≤ price w n a := by
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
  · refine Nat.le_trans (cost_le _ _ _ (operand_length r.code) ?_)
      (addressCost_mono (Nat.mul_le_mul_left 2 h.gates) (Nat.le_refl _))
    intro i hi
    obtain ⟨g,hg,one⟩ := List.mem_flatMap.mp hi
    have both := h.uses _ hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one
    rcases one with rfl | rfl
    · exact both.1
    · exact both.2
  · apply cost_le
    · rw [Replay.flat_length,h.bytes]
    · intro i hi
      obtain ⟨v,m,atv⟩ := List.mem_flatMap.mp hi
      exact h.outputs v m i atv

public theorem project_bounds (indices : List Nat) (table : List Row)
    (bounded : ∀ i ∈ indices, i < w) (n : Nat) :
    Bounds (project indices n table) w n (gateCount indices.length n table.length) := by
  constructor
  · simp only [project,rewire_length,gate_count,Nat.le_refl]
  · simp only [project,Lookup.compile,List.length_map,List.length_range]
  · have h := rewire_uses bounded 0 (Lookup.compile indices.length n table).code
    rw [Nat.zero_add,gate_count] at h
    exact h
  · intro v hv i hi
    exact Nat.le_trans (packet_bound (k := indices.length) (out := n)
      (table := table) hv hi) (by omega)

end TlsAuthentication.Foundations.Authority.Columns
