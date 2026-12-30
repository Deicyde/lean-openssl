module

public import TlsAuthentication.Foundations.SignPassiveBudget
public import TlsAuthentication.Foundations.CaPacketDisplacement
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.DrawCapacity

/-!
# Why the syntax test is needed for this particular expansion

Each round reads all three control bits through a branching expression.
The compiler unconditionally emits both children at every split. This
lower bound counts the actual instruction independently of the estimated charge.
It concerns only this compiler, with no lower bound on alternative
realizations of the same passive API functionality.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
open Targets Circuit Authority Signal

private theorem minimum (e : Signal) : 2 ≤ mass e := by
  induction e with
  | source => exact Nat.le_refl _
  | nand a b ha hb => rw [mass]; omega

private theorem counter_min (p : Nat → Nat) (is : List Nat) (n : Nat) :
    n ≤ counter p is n := by
  induction is generalizing n with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [counter]
    exact Nat.le_trans (by unfold mux; omega : n ≤ mux (p i) n n) (ih _)

private theorem tags_min (p : Nat → Nat) (is : List Nat) {n : Nat}
    (f : Nat → Nat) (bound : ∀ j, n ≤ f j) :
    2^is.length * n ≤ tags p is f := by
  induction is generalizing n f with
  | nil =>
    rw [List.length_nil,Nat.pow_zero,Nat.one_mul,tags]
    exact bound _
  | cons i is ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,tags]
    apply ih
    intro j
    have h := bound (2*j+1)
    have k := bound (2*j)
    unfold mux
    omega

public theorem price_min (r : Round) (n : Nat) : 8*n ≤ price r n := by
  unfold price
  dsimp only
  rw [show 8 = 2^r.tag.toList.length by rw [Vector.length_toList]]
  apply tags_min
  intro j
  split
  · exact counter_min _ _ _
  · unfold mux; omega
  · unfold mux; omega
  · exact Nat.le_refl _

public theorem copies (rs : Program) (r : Round) (j : Nat) :
    2 * 8^rs.length ≤ columns rs r j := by
  induction rs with
  | nil =>
    have h := register_rated (start 0) r j
    change 2 ≤ register r j
    rw [← h.1]
    exact minimum _
  | cons s rs ih =>
    change 2 * 8^(rs.length+1) ≤ price s (columns rs r j)
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 8]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 ih) (price_min _ _)

public theorem count_min (rs : Program) (r : Round) :
    6 * 8^rs.length ≤ gateCount rs r := by
  have h : ∀ is : List Nat, is.length * (2*8^rs.length) ≤ (is.map (columns rs r)).sum := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add (copies _ _ _) ih
  have len : 3 ≤ (r.tag.toList ++ r.argument).length := by
    rw [List.length_append,Vector.length_toList]; omega
  have total := Nat.le_trans (Nat.mul_le_mul_right _ len) (h _)
  unfold gateCount
  omega

public theorem instruction_count (q : Resources) (width : Nat) (rs : Program) (r : Round) :
    (instruction q width rs r).first.code.length = gateCount rs r + 1 := by
  simp only [instruction,Source.op,Source.ask,Online.Ask.query,Registers.Outputs.compile,
    Packet.length_relocate,Source.select,List.length_append,List.length_singleton,exact_count]

public theorem lower (q : Resources) (width : Nat) (rs : Program) (r : Round) :
    36 * 8^rs.length ≤ (instruction q width rs r).size := by
  let op := instruction q width rs r
  have h := Generator.cost (op.first.code.flatMap fun p => [p.1,p.2])
  rw [Lookup.operand_length,show op.first.code.length = _ from instruction_count q width rs r] at h
  have low := count_min rs r
  change _ ≤ op.first.size + op.second.size
  rw [Round.size]
  omega

public theorem calibrated_limit (width : Nat) (rs : Program) (r : Round) (long : 17 ≤ rs.length) :
    Calibration.resources.work < (instruction Calibration.resources width rs r).size := by
  have numeric : Calibration.resources.work < 36*8^17 := by decide +kernel
  exact Nat.lt_of_lt_of_le numeric (Nat.le_trans (Nat.mul_le_mul_left 36
    (Nat.pow_le_pow_right (by decide) long)) (lower _ _ _ _))

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
