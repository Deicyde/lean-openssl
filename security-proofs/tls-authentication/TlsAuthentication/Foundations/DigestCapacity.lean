module

public import TlsAuthentication.Foundations.DigestRecognition
import all TlsAuthentication.Foundations.ReplayCount
import all TlsAuthentication.Foundations.SessionUnion

/-!
# A limitation of the actual full-input lookup circuit

An entire encoded success row simultaneously fixes a service tape and
a public enrollment profile with at least one specified service key.
They are independent. Even the set of samples on which *some* nonce
would be accepted by an eligible dictionary has tiny probability.
This result concerns this specific encoder, not arbitrary circuits.
-/

namespace TlsAuthentication.Foundations.Generator.Dictionary
open Targets Circuit Composition Experiment Origins Authority.Lookup ServiceMass Witness
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources}

@[expose] public def CouldRead (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (xs : List Bits) (u : Ω) :=
  ∃ bs : Bytes, bs.length = 32 ∧ reads (final q xs) (Probe.aux d plan en u) bs

private def MatchRow (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (row : Bits) (u : Ω) :=
  ∃ bs : Bytes, bs.length = 32 ∧
    Agrees (width q) (Probe.aux d plan en u ++ true :: octets bs) row

private theorem one_row (env : Conditional.Environment d plan en q) (row : Bits) :
    d.law.probability (MatchRow d plan en q row) *
      (256 : Rat)^ServiceMass.width plan en ≤ keyMassLimit := by
  by_cases used : ∃ v, d.law.support v ∧ MatchRow d plan en q row v
  · obtain ⟨v,hv,bs,len,seen⟩ := used
    obtain ⟨k,g,mem,_,key,_⟩ := env.enrollment.target v hv
    have present : ServiceKeyPresent (d.publicInput v) k := ⟨g,mem,key⟩
    let tape := serviceTape d plan v
    let has := fun u => ServiceKeyPresent (d.publicInput u) k
    have eq := d.law.independent_event (serviceTape d plan) en.seed
      (d.law.swap_joint _ _ (fun a b => env.coins.seed_service (· = a) (· = b)))
      tape has (by
        intro x y hx hy seed
        have pub := (env.registry.sampled x hx).symm.trans
          ((congrArg en.generate seed).trans (env.registry.sampled y hy))
        unfold has
        rw [(Prod.mk.inj pub).1])
    have sub : d.law.probability (MatchRow d plan en q row) ≤
        d.law.probability (fun u => serviceTape d plan u = tape ∧ has u) := by
      apply Origins.event_le
      rintro u hu ⟨us,lu,agree⟩
      obtain ⟨pub,_,coins,_⟩ := decode env hu hv (success_length lu) (success_length len)
        (fun i hi => (agree i hi).trans (seen i hi).symm)
      exact ⟨coins,by unfold has; rw [pub]; exact present⟩
    rw [eq] at sub
    have fair : d.law.probability (fun u => serviceTape d plan u = tape) *
        (256 : Rat)^ServiceMass.width plan en ≤ 1 :=
      uniform_cover (tape_uniform env.coins) (· = tape) [tape]
        (by intro _ _ h; exact List.mem_singleton.mpr h)
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right sub
      (Rat.le_of_lt (Rat.pow_pos (by decide : (0:Rat) < 256)))) ?_
    rw [Rat.mul_comm (d.law.probability _) (d.law.probability has),Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left fair (d.law.probability_bounds _).1)
      (by rw [Rat.mul_one]; exact env.enrollment.service k)
  · rw [d.law.probability_of_disjoint_support _ (fun u hu h => used ⟨u,hu,h⟩),Rat.zero_mul]
    decide +kernel

public theorem row_mass (env : Conditional.Environment d plan en q) (xs : List Bits) :
    d.law.probability (CouldRead d plan en q xs) * (256 : Rat)^ServiceMass.width plan en ≤
      (xs.length : Rat) * keyMassLimit := by
  induction xs with
  | nil =>
    rw [d.law.probability_of_disjoint_support _ (by
      rintro u hu ⟨bs,_,yes⟩
      obtain ⟨row,mem,_⟩ := (accept (q := q) (xs := []) _).mp yes
      exact List.not_mem_nil mem),Rat.zero_mul,List.length_nil,show ((0:Nat):Rat) = 0 by rfl,Rat.zero_mul]
    exact Rat.le_refl
  | cons row xs ih =>
    have split := d.law.probability_le_add (P := CouldRead d plan en q (row :: xs))
      (Q := CouldRead d plan en q xs) (Bad := MatchRow d plan en q row) (by
        rintro u _ no ⟨bs,len,yes⟩
        obtain ⟨key,mem,ok⟩ := (accept (q := q) (xs := row :: xs) _).mp yes
        rcases List.mem_cons.mp mem with rfl | back
        · exact (no ⟨bs,len,ok⟩).elim
        exact ⟨bs,len,(accept _).mpr ⟨key,back,ok⟩⟩)
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right split
      (Rat.le_of_lt (Rat.pow_pos (by decide : (0:Rat) < 256)))) ?_
    rw [Rat.add_mul,List.length_cons,Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl,
      Rat.add_mul,Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr (one_row env row))

public theorem rows_le_charge (q : Resources) (xs : List Bits)
    (ok : Oracle.Eligible q.generator (detector (final q xs))) : xs.length ≤ q.work := by
  have op := Authority.ReplayTable.operands (network (width q) (rows xs) 0 1)
  rw [network_length,show (rows xs).length = xs.length by rw [rows,List.length_map]] at op
  have enough := Nat.le_mul_of_pos_left xs.length (by unfold stride; omega : 0 < stride (width q))
  have fit := ok.2
  change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size + 0 +
    (final q xs).size ≤ q.work at fit
  simp only [Oracle.Instruction.size,final,Round.size] at fit
  omega


/-- This bound uses the actual description size in the original game.
At least one independent 96-byte service block is always present. -/
public theorem calibrated_capacity
    (env : Conditional.Environment d plan en Calibration.resources) (xs : List Bits)
    (ok : Oracle.Eligible Calibration.resources.generator
      (detector (final Calibration.resources xs))) :
    d.law.probability (CouldRead d plan en Calibration.resources xs) ≤ 1 / 2^840 := by
  have low : 96 ≤ ServiceMass.width plan en :=
    Nat.le_trans (Nat.le_add_right 96 en.signWidth) (Nat.le_mul_of_pos_left _
      env.cost.size.sessions.1)
  have mono := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide : 0 < 256) low)
  rw [Rat.natCast_pow,Rat.natCast_pow] at mono
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := 96) (by decide : (0:Rat) < 256))
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left mono (d.law.probability_bounds _).1)
    (Rat.le_trans (row_mass env xs) ?_)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (rows_le_charge _ xs ok)) (by decide +kernel : 0 ≤ keyMassLimit))
    (by decide +kernel)

/-- For any high-mass event, discarding the matching samples leaves
at least the event mass minus the capacity. No hash premise is used. -/
public theorem missed_mass
    (env : Conditional.Environment d plan en Calibration.resources) (xs : List Bits)
    (ok : Oracle.Eligible Calibration.resources.generator
      (detector (final Calibration.resources xs))) (P : Ω → Prop) :
    d.law.probability P ≤ 1 / 2^840 + d.law.probability (fun u =>
      P u ∧ ¬ CouldRead d plan en Calibration.resources xs u) := by
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.add_le_add_right.mpr (calibrated_capacity env xs ok))
  exact fun _ _ no hit => Classical.byContradiction fun miss => no ⟨hit,miss⟩

public theorem no_exact_table
    (env : Conditional.Environment d plan en Calibration.resources) (xs : List Bits)
    (ok : Oracle.Eligible Calibration.resources.generator
      (detector (final Calibration.resources xs))) {P : Ω → Prop}
    (large : Calibration.errors.generator < d.law.probability P) :
    ∃ u, d.law.support u ∧ P u ∧
      ∀ bs : Bytes, bs.length = 32 → ¬ reads (final Calibration.resources xs)
        (Probe.aux d plan en u) bs := by
  apply Classical.byContradiction
  intro none
  apply Rat.not_le.mpr large
  refine Rat.le_trans (Origins.event_le _ ?_) (Rat.le_trans (calibrated_capacity env xs ok)
    (by decide +kernel))
  exact fun u hu hit => Classical.byContradiction fun no =>
    none ⟨u,hu,hit,fun bs len yes => no ⟨bs,len,yes⟩⟩

end TlsAuthentication.Foundations.Generator.Dictionary
