module

public import TlsAuthentication.Foundations.DrawReadout

/-!
# Compare both sides with independently chosen hash players

Only total probability is charged. A replay can be selected after fixing
all independent randomness except the hash challenge. Extra captures and
extra wins on the ideal side can compensate for misses on either side.
-/

namespace TlsAuthentication.Foundations.Origins.Readout
open Targets Circuit Composition Experiment Spec.TlsConn Generator TranscriptReplay
open Dictionary (Hit nonce)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker}

@[expose] public def Balanced (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (t : TestRound d.limits)
    (pick : Ω × Bytes → HashWire.Trial d.limits) (slack : Rat) : Prop :=
  d.law.probability (Hit d q a SignedOmission) + (joint d q).probability (Ideal d plan en t) ≤
    d.law.probability (Real d plan en a t) + (joint d q).probability (RepresentsAt pick) + slack

private theorem sum_le {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

public theorem charge (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    {t : TestRound d.limits} {pick : Ω × Bytes → HashWire.Trial d.limits} {slack : Rat}
    (balance : Balanced d plan en q a t pick slack) :
    d.law.probability (Hit d q a SignedOmission) ≤ e.generator + e.hash + slack := by
  have both := sum_le (transfer (e := e) env gen a t) (price (e := e) env hash pick)
  have paid := Rat.le_trans balance (Rat.add_le_add_right.mpr both)
  rw [Rat.add_comm _ e.generator,Rat.add_assoc e.generator,
    Rat.add_comm _ e.hash,← Rat.add_assoc e.generator,Rat.add_assoc,
    Rat.add_comm _ slack,← Rat.add_assoc] at paid
  exact Rat.add_le_add_right.mp paid

/-- A check using only the two kinds of error, discarding all surplus wins. -/
@[expose] public noncomputable def errors (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (t : TestRound d.limits)
    (pick : Ω × Bytes → HashWire.Trial d.limits) :=
  d.law.probability (fun u => Hit d q a SignedOmission u ∧
    ¬ t.bit (Probe.aux d plan en u) (nonce d a u)) +
  (joint d q).probability (fun x => Ideal d plan en t x ∧ ¬ RepresentsAt pick x)

public theorem by_errors (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (t : TestRound d.limits) (pick : Ω × Bytes → HashWire.Trial d.limits) :
    Balanced d plan en q a t pick (errors d plan en q a t pick) := by
  have before := d.law.probability_le_add (P := Hit d q a SignedOmission) (Q := Real d plan en a t)
    (Bad := fun u => Hit d q a SignedOmission u ∧ ¬ t.bit (Probe.aux d plan en u) (nonce d a u))
    (fun _ hu no yes => (real_iff env a t hu yes).mpr
      (Classical.byContradiction fun miss => no ⟨yes,miss⟩))
  have after := (joint d q).probability_le_add (P := Ideal d plan en t) (Q := RepresentsAt pick)
    (Bad := fun x => Ideal d plan en t x ∧ ¬ RepresentsAt pick x)
    (fun _ _ no yes => Classical.byContradiction fun miss => no ⟨yes,miss⟩)
  refine Rat.le_trans (sum_le before after) ?_
  apply (fun {x y : Rat} (eq : x = y) => show x ≤ y from eq ▸ Rat.le_refl)
  unfold errors
  ac_rfl

public theorem approximate (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (a : d.Attacker) (t : TestRound d.limits) (pick : Ω × Bytes → HashWire.Trial d.limits) :
    d.law.probability (Hit d q a SignedOmission) ≤
      e.generator + e.hash + errors d plan en q a t pick :=
  charge (e := e) env gen hash (by_errors env a t pick)

public theorem uncovered (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (excess : TranscriptReplay.Excess d plan en q e a)
    (t : TestRound d.limits) (pick : Ω × Bytes → HashWire.Trial d.limits) :
    ¬ Balanced d plan en q a t pick e.hash ∧ e.hash < errors d plan en q a t pick := by
  have high := Rat.not_le.mpr excess.mass
  rw [show (2:Rat) = 1+1 by decide +kernel,Rat.add_mul,Rat.one_mul,← Rat.add_assoc] at high
  exact ⟨fun ok => high (charge (e := e) env gen hash ok),
    Rat.not_le.mp fun low => high (Rat.le_trans (approximate (e := e) env gen hash a t pick)
      (Rat.add_le_add_left.mpr low))⟩

end TlsAuthentication.Foundations.Origins.Readout
