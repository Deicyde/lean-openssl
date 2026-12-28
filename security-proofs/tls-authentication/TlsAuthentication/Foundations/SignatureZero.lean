module

public import TlsAuthentication.Contract
public import TlsAuthentication.Foundations.CopyMove
public import TlsAuthentication.Foundations.SignaturePayload
public import TlsAuthentication.Foundations.Partition

/-!
# What exact zero error means for the signature game

An authorized capture supplies a bounded accepted payload. The game ranges
over every fixed representable final answer, including a literal answer
with no queries and therefore an empty oracle history. For each atom in
the finite law, one such fixed player covers that atom's authorized event.
A zero bound on every player then forces the whole event to have zero mass.

This also excludes authorized honest flights of positive mass. It does
not handle a positive error by choosing a player after sampling.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources}

private theorem copy_price (env : Conditional.Environment d plan en q) :
    6*q.endpoint + 2^22 ≤ (q.limits d.limits.rounds).work := by
  change 6*q.endpoint + 2^22 ≤ q.work
  have floor : 2^24 ≤ q.endpoint :=
    Nat.le_trans env.cost.traffic (Nat.le_trans (by omega :
      d.limits.work ≤ d.limits.work + d.limits.rounds + 1) env.cost.size.network)
  have paid : q.endpoint * 65 ≤ q.work :=
    Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ env.cost.depth))
      env.cost.simulation
  omega

private theorem literal_at (env : Conditional.Environment d plan en q)
    {r : Recorder} {a : d.Attacker} {ω : Ω} (hw : d.law.support ω)
    (authorized : d.game.AtFlight r a (fun p _ _ _ w => p.Allows p.cfg.host w.key) ω) :
    ∃ player, Oracle.Eligible (q.limits d.limits.rounds) player ∧
      Win d.game.server (d.game.initial ω) (d.game.publicInput ω)
        (plan.signCoins (d.game.initial ω)) plan.slots player := by
  obtain ⟨_, _, _, _, _, _, _, _, cap, allowed⟩ := authorized
  obtain ⟨m, _, tag, _, index, _, left, right, entry, alg, lookup, _, scheme, accepted⟩ :=
    captured_payload env.cost hw cap allowed
  refine ⟨Oracle.CopyMove.player q.endpoint m, Oracle.CopyMove.eligible _ _
    (Nat.le_of_lt left) (Nat.le_of_lt right) (copy_price env), ?_⟩
  unfold Win
  rw [Oracle.CopyMove.run q.endpoint m tag index]
  exact ⟨entry, alg, lookup, scheme, List.not_mem_nil, List.not_mem_nil, accepted⟩

/-- With exact zero primitive error, even an authorized flight with a
prior service signature has zero probability. No recorder completeness
or assumptions about the cost of simulating the client are needed here. -/
public theorem zero_authorized (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) 0)
    (r : Recorder) (a : d.Attacker) :
    d.law.probability (d.game.AtFlight r a (fun p _ _ _ w => p.Allows p.cfg.host w.key)) ≤ 0 := by
  let P := d.game.AtFlight r a (fun p _ _ _ w => p.Allows p.cfg.host w.key)
  refine d.law.by_cells (fun ω => ω) P (fun _ => False)
    (fun x _ => x ≤ 0) Rat.le_refl ?_ ?_
  · intro x _ y _ hx hy
    simpa only [Rat.add_zero] using Rat.le_trans (Rat.add_le_add_right.mpr hx)
      (Rat.add_le_add_left.mpr hy)
  · intro u
    by_cases hu : d.law.support u ∧ P u
    · obtain ⟨player, eligible, win⟩ := literal_at env hu.1 hu.2
      refine Rat.le_trans ?_ (game player eligible)
      have sub := d.law.probability_le_add (P := fun ω => ω = u ∧ P ω)
        (Q := fun ω => Win d.game.server (d.game.initial ω) (d.game.publicInput ω)
          (plan.signCoins (d.game.initial ω)) plan.slots player)
        (Bad := fun _ => False) (fun ω _ _ h => h.1.symm ▸ win)
      rw [d.law.probability_false, Rat.add_zero] at sub
      exact sub
    · rw [d.law.probability_of_disjoint_support _ (by
        rintro ω hw ⟨rfl, hp⟩
        exact hu ⟨hw, hp⟩)]
      exact Rat.le_refl

public theorem zero_new (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) 0)
    (r : Recorder) (a : d.Attacker) :
    d.law.probability (d.game.AtFlight r a
      (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w)) ≤ 0 := by
  refine Rat.le_trans ?_ (zero_authorized env game r a)
  have sub := d.law.probability_le_add
    (P := d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w))
    (Q := d.game.AtFlight r a (fun p _ _ _ w => p.Allows p.cfg.host w.key))
    (Bad := fun _ => False) (by
      rintro ω _ _ ⟨v, done, yes, fresh, last, t, b, w, cap, allowed, _⟩
      exact ⟨v, done, yes, fresh, last, t, b, w, cap, allowed⟩)
  simpa only [d.law.probability_false, Rat.add_zero] using sub

end TlsAuthentication.Foundations.Signatures
