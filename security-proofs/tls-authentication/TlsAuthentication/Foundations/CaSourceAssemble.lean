module

public import TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.CaSynthesisJoin
import all TlsAuthentication.Foundations.CaPacketTrial
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.Extract

/-! # A single paid offset selector over all fragments

A fragment may have any number of output wires. Only the first 16 KiB
of their concatenation feed the TLS field extractor. The 14 selector
bits are taken from the final round's own register file.
-/

namespace TlsAuthentication.Foundations.Authority.Packet.Fragments
open Targets Circuit Lookup Extract Exact Columns

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {l : Limits}

private theorem wired (q : Resources) (ts : List (Trial l)) :
    ∀ v ∈ (assemble q ts).packet, ∀ i ∈ v.toList,
      i ≤ (assemble q ts).code.length + q.endpoint + 2 := by
  induction ts with
  | nil => intro _ h; cases h
  | cons t ts ih =>
    intro v hv i hi
    simp only [assemble,join,Trial.relocated,replay,List.length_append,Columns.shifted,
      length_relocate] at hv ⊢
    rcases List.mem_append.mp hv with left | right
    · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp left
      rw [Vector.toList_map] at hi
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
      have := ih _ mem _ m
      omega
    · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp right
      rw [Vector.toList_map] at hi
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
      rw [Vector.toList_map] at m
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
      have := pin_le (Packet.bounded t q) t.round.code.length k
      exact Nat.le_trans (move_bound _ _ _) (by omega)

private theorem source_bound (q : Resources) (ts : List (Trial l)) (i : Nat) :
    source (assemble q ts).packet i ≤ (assemble q ts).code.length + q.endpoint + 2 := by
  unfold source
  cases read : (assemble q ts).packet[i/8]? with
  | none => simp
  | some v =>
    have m := List.mem_of_getElem? read
    have h : i%8 < v.toList.length := by rw [Vector.length_toList]; omega
    have lim := wired q ts v m _ (List.getElem_mem h)
    rw [Vector.getElem_toList] at lim
    exact lim

@[expose] public def selector (q : Resources) (ts : List (Trial l)) (t : Trial l) : Offset :=
  (t.selector q).map (move (assemble q ts).code.length t.round.code.length)

private theorem control (q : Resources) (ts : List (Trial l)) (t : Trial l) :
    ∀ i ∈ (selector q ts t).toList, i ≤ (assemble q (t::ts)).code.length + q.endpoint + 2 := by
  intro i hi
  rw [selector,Vector.toList_map,Trial.selector,Vector.toList_map] at hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
  have := pin_le (Packet.bounded t q) t.round.code.length k
  simp only [assemble,join,Trial.relocated,replay,List.length_append,Columns.shifted,length_relocate]
  exact Nat.le_trans (move_bound _ _ _) (by omega)

private theorem header {n : Nat} {r : Replay} (low : 2^24 ≤ n) (len : r.code.length ≤ n) :
    indicesSize (r.code.flatMap fun p => [p.1,p.2]) ≤ n + fee r.code := by
  have room := output_room low
  unfold addressCost at room
  have bound := Replay.bits_mono (show 2 * r.code.length ≤ n+n+2 by omega)
  rw [indicesSize,operand_length]
  exact Nat.add_le_add_right (Nat.le_trans bound (by omega)) _

@[expose] public def player (q : Resources) (ts : List (Trial l)) (t : Trial l) :=
  (Packet.shifted (assemble q (t::ts)) (selector q ts t)).player 0

/-- The round count and sum of original descriptions are charged once.
There is no extra cap on the number of network packets. -/
public theorem eligible (cost : Adequate d plan en q) {ts : List (Trial d.limits)}
    {t : Trial d.limits} (paid : Circuit.Eligible d.limits ((t::ts).map Trial.round)) :
    Oracle.Eligible (q.limits 0) (player q ts t) := by
  have low := cost.traffic
  have nw := cost.size.network
  have floor : 2^24 ≤ q.endpoint := by omega
  have small := Nat.le_trans paid.2 (show d.limits.work ≤ q.endpoint by omega)
  obtain ⟨len,feeBound⟩ := assembled floor small
  have count := paid.1
  rw [List.length_map] at count
  have total := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ cost.depth)) cost.simulation
  have many := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ count)) cost.simulation
  rw [Nat.mul_succ] at many
  have room : 65*q.endpoint ≤ q.work := by omega
  have n : q.endpoint ≤ q.work / 61 := by omega
  have old := header floor (Nat.le_trans len small)
  apply Replay.eligible_of_size
  refine Nat.le_trans (projected_cost (n := q.work / 61) (by omega) _ _
    (by omega) (by omega) ?_ ?_) (by change _ ≤ q.work; omega)
  · intro i
    exact Nat.le_trans (source_bound _ _ _) (by omega)
  · intro i mem
    exact Nat.le_trans (control _ _ _ i mem) (by omega)

end TlsAuthentication.Foundations.Authority.Packet.Fragments
