module

public import TlsAuthentication.Foundations.CaExactVisible
import all TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.Extract

/-!
# Reading a certificate field from an actual round's internal registers

A protected network packet may bear no resemblance to the certificate
bytes. Reroute the output to any register addresses, including intermediate
NAND results. This pays for all eight addresses per byte even when the
original network program already spent its entire allowance.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Circuit Lookup Extract Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

/-- Even for an arbitrarily large endpoint bound, one endpoint's worth
of description bits covers the extra output wires and terminal framing. -/
public theorem output_room {n : Nat} (low : 2^24 ≤ n) :
    addressCost (8*16384) (n+n+2) + 54 ≤ n := by
  have grow (k : Nat) : 131072 * (2 * (24+k) + 10) ≤ 2^(24+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc,Nat.pow_succ]
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      rw [Nat.mul_assoc 131072]
      exact Nat.mul_le_mul_left 131072 (by omega)
  have nz : n ≠ 0 := by omega
  have lg := (Nat.le_log2 nz).mpr low
  have arith := grow (n.log2 - 24)
  rw [Nat.add_sub_of_le lg] at arith
  have high : (n+n+2).log2 < n.log2+1+1+1 := by
    apply (Nat.log2_lt (by omega : n+n+2 ≠ 0)).mpr
    have : n < 2^(n.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have body := Nat.log2_self_le nz
  rw [addressCost,show (natBits (8*16384)).length = 37 by decide +kernel]
  have cost : (natBits (n+n+2)).length ≤ 2*n.log2+9 := by
    simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      List.length_map,List.length_range]
    omega
  refine Nat.le_trans ?_ (Nat.le_trans arith body)
  rw [show 2 * n.log2 + 10 = (2 * n.log2 + 9) + 1 by omega,Nat.mul_succ]
  have scale := Nat.mul_le_mul_left 131072 cost
  change 37 + 131072 * _ + 54 ≤ _
  omega

private theorem replaced_size (r : Round) (pins : List Nat) (out : List (Vector Nat 8))
    (ok : Admissible pins) (bound : ∀ i ∈ pins, i ≤ q.endpoint + 2)
    (code : r.code.length ≤ q.endpoint) (len : out.length ≤ 16384)
    (low : 2^24 ≤ q.endpoint) :
    (replay pins {r with packet := out}).size + 54 ≤ 64*r.size + q.endpoint := by
  have all := replay_size ok r
  let outputs := out.map (Vector.map (atGate pins r.code.length))
  have fit : ∀ i ∈ outputs.flatMap Vector.toList, i ≤ q.endpoint+q.endpoint+2 := by
    intro i hi
    obtain ⟨v,hv,hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    rw [Vector.toList_map] at hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold atGate
    split
    · omega
    · cases h : pins[j - (r.code.length + 2)]? with
      | none => simp only [Option.getD_none]; omega
      | some k =>
        have := bound k (List.mem_of_getElem? h)
        simp only [Option.getD_some]
        omega
  have len' : outputs.length ≤ 16384 := by rw [List.length_map]; exact len
  have cost := cost_le _ _ _ (Replay.flat_length outputs) fit
  have price := Nat.le_trans cost
    (addressCost_mono (Nat.mul_le_mul_left 8 len') (Nat.le_refl _))
  have head := Nat.le_trans (Nat.add_le_add_right price 54) (output_room low)
  simp only [outputs,replay,Replay.size] at all head ⊢
  omega

public theorem registers_affordable (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (r : Round) (member : r ∈ a.val)
    (pins : List Nat) (ok : Admissible pins) (bound : ∀ i ∈ pins, i ≤ q.endpoint + 2)
    (out : List (Vector Nat 8)) (len : out.length ≤ 16384) :
    (replay pins {r with packet := out}).size + 54 ≤ q.work := by
  have price := Nat.le_trans (round_le member) a.property.2
  have nw := env.cost.size.network
  have code : r.code.length ≤ q.endpoint := by
    have count := ReplayTable.operands r.code
    unfold Round.size at price
    omega
  have low := env.cost.traffic
  have total := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ env.cost.depth)) env.cost.simulation
  have size := replaced_size (q := q) r pins out ok bound code len (by omega)
  omega

private theorem history_limit {width n : Nat} (le : width ≤ n) (answers : Bits) :
    ∀ i ∈ historyPins width answers, i ≤ n+2 := by
  intro i hi
  rcases List.mem_append.mp hi with left | right
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp left
    have := List.mem_range.mp hj
    omega
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
    split <;> omega

/-- This applies even if the transmitted packet is encrypted. The selected
register list, the offset, and the guess of the preceding replies may all
depend on independent advice. The round itself is an actual program member. -/
public theorem registers_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (r : Round) (member : r ∈ a.val)
    (width offset : Advice d → Nat) (answers : Advice d → Bits)
    (out : Advice d → List (Vector Nat 8)) (len : ∀ z, (out z).length ≤ 16384) :
    d.law.probability (fun ω =>
      let z := advice d plan ω
      let pub := initialBits (d.publicInput ω)
      pub.length = width z ∧ (en.book ω).Forgery (candidateAt
        ((Replay.mk r.code (out z)).bytes (pub ++ answers z)) (offset z))) ≤ e.authority := by
  let pins := fun z => historyPins (min (width z) q.endpoint) (answers z)
  let sim := fun z => replay (pins z) {r with packet := out z}
  refine sampled_bound (q := q) (e := e) env.registry env.coins ca
    (fun z => (sim z).player (offset z)) ?_ _ ?_
  · intro z
    exact Replay.eligible_of_size _ _ (registers_affordable env a r member (pins z)
      (history_allowed _ _) (history_limit (Nat.min_le_right _ _) _) (out z) (len z))
  intro ω hw event
  let z := advice d plan ω
  let pub := initialBits (d.publicInput ω)
  have bound := env.cost.size.material ω hw
  have le : pub.length ≤ q.endpoint := by
    simp only [authorityInput,Deployment.game,List.length_append] at bound
    unfold pub
    omega
  have width_eq : min (width z) q.endpoint = pub.length := by
    have h : pub.length = width z := event.1
    omega
  have eq : (sim z).bytes (authorityInput d.game en.book ω) =
      (Replay.mk r.code (out z)).bytes (pub ++ answers z) := by
    rw [show sim z = replay (pins z) {r with packet := out z} by rfl,replay_bytes]
    simp only [pins,width_eq,authorityInput,Deployment.game,List.append_assoc,pub,history_read]
  have read := (sim z).correct_of_nonempty (offset z) (authorityInput d.game en.book ω)
    (List.prefix_refl _) (by rw [eq]; exact event.2.nonempty)
  rw [read,eq]
  exact event.2

end TlsAuthentication.Foundations.Authority.Exact
