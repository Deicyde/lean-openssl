module

public import TlsAuthentication.Foundations.SignExactSwitch
public import TlsAuthentication.Foundations.SignExact
import all TlsAuthentication.Foundations.SignSynthesisRound

/-!
# A selective signature player independent of the number of rows

A single public input wire chooses between two checked terminal packets.
The two cases can each contain arbitrarily many different public inputs,
execution traces and sign tapes. Neither branch simulates the queries.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Switch
open Targets Targets.Recorder Composition Experiment Circuit Oracle.Packed Synthesis
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d} {i : Nat}
  {r : Recorder} {ε : Rat}

@[expose] public def width (q : Resources) : Nat := q.endpoint / 8 + 1

private theorem index_limit : q.endpoint < UInt8.size ^ width q := by
  change q.endpoint < (2^8)^(q.endpoint / 8 + 1)
  rw [← Nat.pow_mul]
  exact Nat.lt_trans (show q.endpoint < 8*(q.endpoint / 8 + 1) by omega) Nat.lt_two_pow_self

@[expose] public def player (q : Resources) (i : Nat) (x y : Oracle.Move) : Oracle.Player :=
  Oracle.Packed.player (width q)
    (replay i (width q + 3 + 146)
      (encode (width q) x.tag x.index x.left) (encode (width q) y.tag y.index y.left))
    (replay i (3 + 65535) (encode 0 0 0 x.right) (encode 0 0 0 y.right))

private theorem sufficient {n w k r : Nat} (hi : i < n) (floor : r + 9000 ≤ n)
    (paid : 65 * n ≤ w) (small : 8*k ≤ n+8) :
    (4*i + 56*(k+3+146) + 16*k + 61) + (4*i + r + 16*0 + 61) ≤ w := by
  have scaled := Nat.mul_le_mul_left 9 small
  omega

public theorem eligible (cost : Adequate d plan en q) (hi : i < q.endpoint)
    (x y : Oracle.Move) :
    Oracle.Eligible (q.limits d.limits.rounds) (player q i x y) := by
  have floor : 2^24 ≤ q.endpoint :=
    Nat.le_trans cost.traffic (Nat.le_trans (by omega :
      d.limits.work ≤ d.limits.work + d.limits.rounds + 1) cost.size.network)
  have paid : q.endpoint * 65 ≤ q.work :=
    Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth)) cost.simulation
  refine ⟨Nat.zero_le _,?_⟩
  change 0 + ((_ : Circuit.Round).size + (_ : Circuit.Round).size) ≤ q.work
  rw [Nat.zero_add]
  apply Nat.le_trans (Nat.add_le_add (round_cost _ _ _ _ _) (round_cost _ _ _ _ _))
  rw [Nat.mul_comm] at paid
  exact sufficient hi (Nat.le_trans (by decide +kernel) floor) paid (by unfold width; omega)

@[expose] public def Valid (p : PublicInput) (m : Oracle.Move) : Prop :=
  m.tag < 8 ∧ m.index < p.directory.length ∧
    m.left.length ≤ 146 ∧ m.right.length < 2^16 ∧
    ∃ entry alg, p.directory[m.index]? = some entry ∧
      scheme m.tag = some alg ∧ Accepts entry.key alg m.left m.right

private theorem win (cost : Adequate d plan en q) {ω : Ω} (hw : d.law.support ω)
    (x y : Oracle.Move) (good : Valid (d.publicInput ω)
      (if wire (initialBits (d.publicInput ω)) i then y else x)) :
    Wins d plan (player q i x y) ω := by
  let input := initialBits (d.publicInput ω)
  let m := if wire input i then y else x
  have valid : Valid (d.publicInput ω) m := good
  obtain ⟨tag,idx,len,right,entry,alg,lookup,scheme,verified⟩ := valid
  have ib := Nat.lt_trans (Nat.lt_of_lt_of_le idx (directory_length cost hw)) index_limit
  have left : m.left.length < 2^16 := by omega
  have hx : encode (width q) m.tag m.index m.left <+:
      (replay i (width q + 3 + 146)
        (encode (width q) x.tag x.index x.left) (encode (width q) y.tag y.index y.left)).bytes input := by
    have eq : encode (width q) m.tag m.index m.left =
        if wire input i then encode (width q) y.tag y.index y.left else
          encode (width q) x.tag x.index x.left := by unfold m; split <;> rfl
    rw [eq]
    apply correct
    rw [← eq,encode_length]
    exact Nat.add_le_add_left len _
  have hy : encode 0 0 0 m.right <+:
      (replay i (3 + 65535) (encode 0 0 0 x.right) (encode 0 0 0 y.right)).bytes input := by
    have eq : encode 0 0 0 m.right =
        if wire input i then encode 0 0 0 y.right else encode 0 0 0 x.right := by
      unfold m; split <;> rfl
    rw [eq]
    apply correct
    rw [← eq,encode_length]
    omega
  unfold Wins Win player
  rw [Oracle.Packed.run _ _ _ _ _ _ _ tag ib left right hx hy]
  exact ⟨entry,alg,lookup,scheme,List.not_mem_nil,List.not_mem_nil,verified⟩

/-- A common verified answer is needed only on the selected runs of
each branch. The answers need not be the same as those in the transcript. -/
@[expose] public def Split (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (r : Recorder) (a : d.Attacker) (z : Advice d) (i : Nat) : Prop :=
  ∀ bit : Bool, ∃ m, ∀ ω, d.law.support ω → Cell d plan r q a z ω →
    wire (initialBits (d.publicInput ω)) i = bit → Valid (d.publicInput ω) m

public theorem covers (cost : Adequate d plan en q) (hi : i < q.endpoint)
    (split : Split d plan q r a z i) : Covers d plan en q r a z := by
  obtain ⟨x,l⟩ := split false
  obtain ⟨y,h⟩ := split true
  apply covers_same
  refine ⟨player q i x y,eligible cost hi _ _,?_⟩
  intro ω hw hit
  apply win cost hw
  cases b : wire (initialBits (d.publicInput ω)) i
  · exact l ω hw hit b
  exact h ω hw hit b

@[expose] public def Decides (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) : Prop :=
  ∀ u v, d.law.support u → d.law.support v →
    Cell d plan (instrument actual) q a z u → Cell d plan (instrument actual) q a z v →
    wire (initialBits (d.publicInput u)) i = wire (initialBits (d.publicInput v)) i →
    policy d plan a z a.val.length (wire (tape d plan q a z a.val.length u)) =
      policy d plan a z a.val.length (wire (tape d plan q a z a.val.length v))

public theorem of_decides (env : Conditional.Environment d plan en q)
    (one : Decides d plan q a z i) : Split d plan q (instrument actual) a z i := by
  intro bit
  by_cases selected : ∃ u, d.law.support u ∧ Cell d plan (instrument actual) q a z u ∧
      wire (initialBits (d.publicInput u)) i = bit
  · obtain ⟨u,hu,first,choice⟩ := selected
    refine ⟨policy d plan a z a.val.length (wire (tape d plan q a z a.val.length u)),?_⟩
    intro ω hw hit sel
    rw [one u ω hu hw first hit (choice.trans sel.symm)]
    have reach := hit
    obtain ⟨adv,_,x,run,yes,_,last,t,b,w,cap,allowed,_⟩ := hit
    rw [tape_eq _ reach run]
    have recd : Recorded d plan a z ω x w := ⟨hw,adv,run,yes,last,t,b,cap⟩
    obtain ⟨tag,idx,len,_,right,entry,alg,lookup,_,scheme,verified⟩ :=
      copies_verified cap (policy_final env recd allowed)
    exact ⟨tag,idx,by rcases len with eq | eq <;> omega,right,entry,alg,lookup,scheme,verified⟩
  exact ⟨⟨0,0,[],[]⟩,fun u hu hit choice => (selected ⟨u,hu,hit,choice⟩).elim⟩

public theorem excess_requires_more (env : Conditional.Environment d plan en q)
    (bad : Excess d plan en q ε a z) (hi : i < q.endpoint) :
    ¬ Decides d plan q a z i :=
  fun one => bad.noPlayer (covers env.cost hi (of_decides env one))

end TlsAuthentication.Foundations.Signatures.Order.Switch
