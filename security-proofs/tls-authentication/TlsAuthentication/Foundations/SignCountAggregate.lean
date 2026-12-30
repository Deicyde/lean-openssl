module

public import TlsAuthentication.Foundations.SignCountWins
public import TlsAuthentication.Foundations.SignBranches
import all TlsAuthentication.Foundations.SignatureZero

/-!
# Aggregate signing comparisons for the two fresh-message branches

For the probability target an eligible player can earn credit anywhere
in the original experiment. A maximum exists because probabilities are
computed from bounded integer masses. It is attained by one player fixed
before observing even the enrollment seed. No pointwise correspondence,
conditioning on advice, or division by a cell probability is required.
-/

namespace TlsAuthentication.Foundations.Signatures.TapeCount
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat} {flag : Bool}

private theorem largest {A : Type} (f : A → Nat) (u : A) (n : Nat) (le : ∀ a, f a ≤ n) :
    ∃ a, ∀ b, f b ≤ f a := by
  induction n with
  | zero => exact ⟨u,fun b => Nat.le_trans (le b) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases top : ∃ a, f a = n+1
    · obtain ⟨a,eq⟩ := top
      exact ⟨a,fun b => eq.symm ▸ le b⟩
    exact ih (fun a => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (le a) (fun eq => top ⟨a,eq⟩)))

/-- The tightest error parameter for the original primitive game is
attained, with no change to the program or query budgets. -/
public theorem maximizer (env : Conditional.Environment d plan en q) :
    ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧
      SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds)
        (d.law.probability (Wins d plan p)) := by
  let Player := {p // Oracle.Eligible (q.limits d.limits.rounds) p}
  let m : Oracle.Move := ⟨0,0,[],[]⟩
  let player : Player := ⟨Oracle.CopyMove.player q.endpoint m,
    Oracle.CopyMove.eligible _ _ (by decide) (by decide) (copy_price env)⟩
  obtain ⟨p,best⟩ := largest (fun t : Player => d.law.mass (Wins d plan t.val)) player
    d.law.total (fun _ => d.law.mass_le_total _)
  refine ⟨p.val,p.property,?_⟩
  intro t ht
  change d.law.probability (Wins d plan t) ≤ d.law.probability (Wins d plan p.val)
  unfold Law.probability
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (best ⟨t,ht⟩))
    (Rat.le_of_lt (Rat.inv_pos.mpr d.law.total_pos))

private theorem unscale_le {x y c : Rat} (hc : 0 < c) (le : x * c ≤ y * c) : x ≤ y := by
  have nz := (Rat.lt_iff_le_and_ne.mp hc).2.symm
  have divided : x * c / c ≤ y * c / c := by
    rw [Rat.div_def,Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  rwa [Rat.mul_div_cancel nz,Rat.mul_div_cancel nz] at divided

/-- Sufficient at a fixed game bound. Only the mass of the chosen
branch is charged, including the original meter condition. -/
public theorem need_le (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (counts : ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ a,
      d.law.probability (Credit.Need d q a flag) * scale plan en ≤ (winCount d plan en p : Rat)) :
    ∀ a, d.law.probability (Credit.Need d q a flag) ≤ ε := by
  obtain ⟨p,ok,all⟩ := counts
  intro a
  refine Rat.le_trans ?_ (game p ok)
  change _ ≤ d.law.probability (Wins d plan p)
  apply unscale_le (scale_pos plan en)
  rw [wins_scaled env.registry env.coins]
  exact all a

/-- For a proof uniform in the primitive bound the aggregate comparison
is necessary as well. The player need not be chosen from a TLS trace. -/
public theorem aggregate_iff (env : Conditional.Environment d plan en q) (flag : Bool) :
    (∀ ε, SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε →
      ∀ a, d.law.probability (Credit.Need d q a flag) ≤ ε) ↔
    ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ a,
      d.law.probability (Credit.Need d q a flag) * scale plan en ≤ (winCount d plan en p : Rat) := by
  refine ⟨?_,fun counts _ game => need_le env game counts⟩
  intro h
  obtain ⟨p,ok,tight⟩ := maximizer env
  refine ⟨p,ok,?_⟩
  intro a
  rw [← wins_scaled env.registry env.coins]
  exact Rat.mul_le_mul_of_nonneg_right (h _ tight a) (Rat.le_of_lt (scale_pos plan en))

/-- One maximizing player suffices for both separate comparisons. This
charges neither the sum nor the union of the two fresh-message events. -/
public theorem both_iff (env : Conditional.Environment d plan en q) :
    (∀ ε, SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε →
      ∀ flag a, d.law.probability (Credit.Need d q a flag) ≤ ε) ↔
    ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ flag a,
      d.law.probability (Credit.Need d q a flag) * scale plan en ≤ (winCount d plan en p : Rat) := by
  constructor
  · intro h
    obtain ⟨p,ok,tight⟩ := maximizer env
    refine ⟨p,ok,?_⟩
    intro b a
    rw [← wins_scaled env.registry env.coins]
    exact Rat.mul_le_mul_of_nonneg_right (h _ tight b a) (Rat.le_of_lt (scale_pos plan en))
  rintro ⟨p,ok,all⟩ _ game b
  exact need_le env game ⟨p,ok,all b⟩

end TlsAuthentication.Foundations.Signatures.TapeCount
