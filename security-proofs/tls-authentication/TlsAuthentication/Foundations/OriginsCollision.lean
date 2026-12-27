module

public import TlsAuthentication.Foundations.FiniteUnion

public import TlsAuthentication.Foundations.OriginsRandom
public import TlsAuthentication.Foundations.Randomness
import TlsAuthentication.Witness.Dispersion
import all TlsAuthentication.Witness.Selection

/-!
# Bound the duplicate ServerHello random event on the actual joint tape

Delete the later of two equal 32-byte blocks. The remaining bytes determine
the original tape, so at most 256^(n-32) length-n tapes can have that equality.
Apply a finite union bound before the network program or client executes.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Witness

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

private def block (i : Nat) (bs : Bytes) : Bytes := (bs.drop i).take 32

private def insertCopy (i j : Nat) (short : Bytes) : Bytes :=
  short.take j ++ block i (short.take j) ++ short.drop j

private theorem restore {i j : Nat} {bs : Bytes} (apart : i + 32 ≤ j)
    (fit : j + 32 ≤ bs.length) (eq : block i bs = block j bs) :
    insertCopy i j (bs.take j ++ bs.drop (j+32)) = bs := by
  have width : (bs.take j).length = j := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have left : block i (bs.take j) = block i bs := by
    unfold block
    rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  rw [insertCopy,List.take_left' width,List.drop_left' width,left,eq,block,
    List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

private theorem duplicate_bound {law : Law Ω} {f : Ω → Bytes} {n i j : Nat}
    (u : Oracle.Uniform law f n) (apart : i + 32 ≤ j) (fit : j + 32 ≤ n) :
    law.probability (fun ω => block i (f ω) = block j (f ω)) ≤ 1 / (256 : Rat)^32 := by
  obtain ⟨xs,width,all⟩ := Site.all_tails (n-32)
  let P := fun bs => block i bs = block j bs
  have cover : ∀ bs : Bytes, bs.length = n → P bs → bs ∈ xs.map (insertCopy i j) := by
    intro bs len eq
    refine List.mem_map.mpr ⟨bs.take j ++ bs.drop (j+32),all _ ?_,restore apart (by omega) eq⟩
    rw [List.length_append,List.length_take,List.length_drop]
    omega
  have count := uniform_cover u P _ cover
  rw [List.length_map,width,Rat.natCast_pow] at count
  have split : (256 : Rat)^n = (256 : Rat)^32 * (256 : Rat)^(n-32) := by
    change ((256 : Nat) : Rat)^n = ((256 : Nat) : Rat)^32 * ((256 : Nat) : Rat)^(n-32)
    rw [← Rat.natCast_pow,← Rat.natCast_pow,← Rat.natCast_pow,← Rat.natCast_mul,
      ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have pos (k : Nat) := Rat.pow_pos (n := k) (by decide : (0 : Rat) < 256)
  apply Rat.le_of_mul_le_mul_right _ (pos n)
  rw [split,← Rat.mul_assoc,← Rat.mul_assoc,Rat.div_mul_cancel
    (Rat.lt_iff_le_and_ne.mp (pos 32)).2.symm,Rat.one_mul,Rat.mul_assoc,← split]
  exact count

private theorem position (coins : IndependentCoins d plan en) {ω : Ω} (hw : d.law.support ω)
    {i : Nat} (lt : i < plan.slots) :
    block (en.width + i * (96 + en.signWidth)) (en.seed ω ++ serviceTape d plan ω) =
      (d.server.ephemeral (d.initial ω) i).take 32 := by
  let part := fun j => d.server.ephemeral (d.initial ω) j ++ plan.signCoins (d.initial ω) j
  let pre := (List.range i).flatMap part
  have width : pre.length = i * (96 + en.signWidth) := by
    have same : ((List.range i).map fun j => (part j).length) =
        (List.range i).map (fun _ => 96 + en.signWidth) := by
      apply List.map_congr_left
      intro j mem
      obtain ⟨ephemeral,sign⟩ := coins.lengths ω hw j (Nat.lt_trans (List.mem_range.mp mem) lt)
      rw [show part j = _ from rfl,List.length_append,ephemeral,sign]
    unfold pre
    rw [List.length_flatMap,same,List.map_const',List.sum_replicate_nat,List.length_range]
  have headLen : (en.seed ω ++ pre).length = en.width + i * (96 + en.signWidth) := by
    rw [List.length_append,coins.seedLength ω hw,width]
  have split : ∃ suffix, serviceTape d plan ω = pre ++ part i ++ suffix := by
    unfold serviceTape
    rw [show plan.slots = i.succ + (plan.slots-i.succ) by omega,List.range_add,
      List.flatMap_append,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,rfl⟩
  obtain ⟨suffix,joined⟩ := split
  rw [block,joined,← List.append_assoc,← List.append_assoc,List.append_assoc
    (en.seed ω ++ pre),List.drop_left' headLen]
  unfold part
  rw [List.append_assoc,List.take_append_of_le_length]
  rw [(coins.lengths ω hw i lt).1]
  decide

private theorem eq_le {a b : Rat} (eq : a = b) : a ≤ b := by rw [eq]; exact Rat.le_refl

private theorem earlier (coins : IndependentCoins d plan en) {i j : Nat}
    (order : i < j) (bound : j < plan.slots) :
    d.law.probability (fun ω =>
      (d.server.ephemeral (d.initial ω) i).take 32 =
        (d.server.ephemeral (d.initial ω) j).take 32) ≤ 1 / (256 : Rat)^32 := by
  let offset := fun k => en.width + k * (96 + en.signWidth)
  have step (a b : Nat) (lt : a < b) : offset a + 32 ≤ offset b := by
    have mul := Nat.mul_le_mul_right (96 + en.signWidth) lt
    rw [Nat.succ_mul] at mul
    unfold offset
    omega
  refine Rat.le_trans (eq_le ?_)
    (duplicate_bound coins.joint (step i j order) (step j plan.slots bound))
  apply d.law.probability_congr
  intro ω hw
  rw [position coins hw (Nat.lt_trans order bound),position coins hw bound]

/-- The collision term charged by Advantages.link follows from the joint
byte distribution, even when the service and adversary are adaptive. -/
public theorem repeated_random_bound (coins : IndependentCoins d plan en) :
    d.law.probability (fun ω => RepeatedRandom d.server plan (d.initial ω)) ≤
      ((plan.slots : Rat) * plan.slots) / ((256 : Rat)^32) := by
  let P := fun i j (ω : Ω) => i ≠ j ∧
    (d.server.ephemeral (d.initial ω) i).take 32 =
      (d.server.ephemeral (d.initial ω) j).take 32
  have single (i : Nat) (hi : i < plan.slots) (j : Nat) (hj : j < plan.slots) :
      d.law.probability (P i j) ≤ 1 / (256 : Rat)^32 := by
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · refine Rat.le_trans (eq_le ?_) (earlier coins lt hj)
      exact d.law.probability_congr fun _ _ => and_iff_right (Nat.ne_of_lt lt)
    · rw [eq]
      have empty : d.law.probability (P j j) = 0 := by simp [P]
      rw [empty]
      decide +kernel
    · refine Rat.le_trans (eq_le ?_) (earlier coins gt hi)
      exact d.law.probability_congr fun _ _ =>
        (and_iff_right (Nat.ne_of_gt gt)).trans eq_comm
  change d.law.probability (fun ω => ∃ i, i < plan.slots ∧ ∃ j, j < plan.slots ∧ P i j ω) ≤ _
  have both := Law.union_bound d.law plan.slots (fun i ω => ∃ j, j < plan.slots ∧ P i j ω)
    ((plan.slots : Rat) * (1 / (256 : Rat)^32))
    (fun i hi => Law.union_bound d.law plan.slots (P i) _ (single i hi))
  simpa only [Rat.div_def,Rat.one_mul,Rat.mul_assoc] using both

end TlsAuthentication.Foundations.Origins
