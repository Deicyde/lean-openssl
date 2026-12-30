module

public import TlsAuthentication.Foundations.CaPacketHistory
public import TlsAuthentication.Foundations.CaSynthesisJoin
import all TlsAuthentication.Foundations.CaPacketDisplacement
import all TlsAuthentication.Foundations.CaPacketTrial
import all TlsAuthentication.Foundations.CaSynthesisJoin
import all TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.Lookup

/-! # Replaying several network rounds in one register file

Each round can use its own projection of the authority tape and select
arbitrary internal bytes. References to earlier gates in the same round
do not move. Other references pay at most three times their old price,
plus a small allowance for the first gates of each round.
-/

namespace TlsAuthentication.Foundations.Authority.Packet.Fragments
open Targets Circuit Lookup Extract Exact Columns Signatures.Order.Registers

variable {l : Limits}

/-- Fragments are accumulated from the last output to the first. -/
@[expose] public def assemble (q : Resources) : List (Trial l) → Replay
  | [] => ⟨[],[]⟩
  | t :: ts => join (assemble q ts) (t.relocated q)

private theorem allowance {n : Nat} (low : 2^24 ≤ n) :
    16 * (threshold n * (4*n.log2+18)) ≤ n := by
  have grow (k : Nat) : 16 * (8*(12+k)+22) ≤ 2^(12+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc 12 k 1,Nat.pow_succ]
      omega
  have nz : n ≠ 0 := by omega
  have log := (Nat.le_log2 nz).mpr low
  have step := grow (n.log2/2-12)
  rw [Nat.add_sub_of_le (by omega : 12 ≤ n.log2/2)] at step
  have h : 16 * (4*n.log2+18) ≤ threshold n := by unfold threshold; omega
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  unfold threshold
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : n.log2/2+n.log2/2 ≤ n.log2))
    (Nat.log2_self_le nz)

public theorem pin_le {n : Nat} {pins : List Nat}
    (hs : ∀ i ∈ pins, i ≤ n+2) (k i : Nat) : atGate pins k i ≤ k+n+2 := by
  unfold atGate
  split
  · omega
  cases eq : pins[i-(k+2)]? with
  | none => simp only [Option.getD_none]; omega
  | some p =>
    have le := hs p (List.mem_of_getElem? eq)
    simp only [Option.getD_some]
    omega

private theorem one {n : Nat} (low : 2^24 ≤ n) {pins : List Nat}
    (hs : ∀ i ∈ pins, i ≤ n+2) {a k : Nat} (hk : a+k ≤ n) (i : Nat) :
    (natBits (move a k (atGate pins k i))).length ≤
      3 * (natBits i).length + (if k < threshold n then 2*n.log2+9 else 0) := by
  by_cases old : i < k
  · rw [atGate,ite_eq_left (by omega),move,ite_eq_left old]
    omega
  let j := move a k (atGate pins k i)
  have src : j ≤ n+n+2 := Nat.le_trans (move_bound _ _ _) (by
    have := pin_le hs k i
    omega)
  have high : j.log2 ≤ n.log2+3 := by
    by_cases nz : j = 0
    · rw [nz,show Nat.log2 0 = 0 by rfl]; omega
    have alt : j.log2 < n.log2+1+1+1 := by
      apply (Nat.log2_lt nz).mpr
      have : n < 2^(n.log2+1) := Nat.lt_log2_self
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    omega
  unfold j at high
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    List.length_map,List.length_range]
  split
  · omega
  · rename_i late
    unfold threshold at late
    have big := (Nat.le_log2 (by omega : n ≠ 0)).mpr low
    have pos : 2^1 ≤ 2^(n.log2/2) := Nat.pow_le_pow_right (by decide) (by omega)
    have head := (Nat.le_log2 (by omega : i ≠ 0)).mpr (show 2^1 ≤ i by omega)
    have lower := (Nat.le_log2 (by omega : i ≠ 0)).mpr
      (show 2^(n.log2/2) ≤ i by omega)
    omega

@[expose] public def fee (c : Code) := ((operands c).map (fun i => (natBits i).length)).sum

private theorem piece_fee {n : Nat} (low : 2^24 ≤ n) {pins : List Nat} (hs : ∀ i ∈ pins, i ≤ n+2)
    (c : Code) (a k : Nat) (size : a+k+c.length ≤ n) :
    fee (shift a k (relocate pins k c)) ≤
      3 * fee c + (threshold n - k) * (4*n.log2+18) := by
  induction c generalizing k with
  | nil =>
    simp only [fee,operands,relocate,Columns.shift,List.flatMap_nil,List.map_nil,List.sum_nil]
    omega
  | cons g rest ih =>
    rw [List.length_cons] at size
    have sub := ih (k+1) (by omega)
    have left := one low hs (show a+k ≤ n by omega) g.1
    have right := one low hs (show a+k ≤ n by omega) g.2
    simp only [fee,operands,relocate,Columns.shift,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons] at sub ⊢
    by_cases small : k < threshold n
    · rw [show threshold n-k=threshold n-(k+1)+1 by omega,Nat.succ_mul (threshold n-(k+1))]
      rw [ite_eq_left small] at left right
      omega
    · rw [ite_eq_right small] at left right
      rw [Nat.sub_eq_zero_of_le (by omega : threshold n ≤ k+1),Nat.zero_mul] at sub
      omega

private theorem fee_append (x y : Code) : fee (x ++ y) = fee x + fee y := by
  simp only [fee,operands,List.flatMap_append,List.map_append,List.sum_append]

public theorem assembled {q : Resources} (low : 2^24 ≤ q.endpoint)
    {ts : List (Trial l)} (small : Circuit.size (ts.map Trial.round) ≤ q.endpoint) :
    (assemble q ts).code.length ≤ Circuit.size (ts.map Trial.round) ∧
    16 * fee (assemble q ts).code ≤
      48 * Circuit.size (ts.map Trial.round) + q.endpoint * ts.length := by
  induction ts with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons t ts ih =>
    rw [List.map_cons,show Circuit.size (t.round :: ts.map Trial.round) =
      t.round.size + Circuit.size (ts.map Trial.round) from rfl] at small ⊢
    obtain ⟨len,price⟩ := ih (by omega)
    have cnt : t.round.code.length ≤ t.round.size := by
      have := ReplayTable.operands t.round.code
      unfold Round.size
      omega
    have intrinsic : fee t.round.code ≤ t.round.size := by
      unfold fee operands Round.size indicesSize
      omega
    have next := piece_fee low (Packet.bounded t q) t.round.code (assemble q ts).code.length 0 (by omega)
    rw [Nat.sub_zero] at next
    have extra := allowance low
    simp only [assemble,join,Trial.relocated,replay,List.length_append,Columns.shifted,
      length_relocate,fee_append,List.length_cons,Nat.mul_succ]
    omega

end TlsAuthentication.Foundations.Authority.Packet.Fragments
