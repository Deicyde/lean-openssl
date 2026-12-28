module

public import TlsAuthentication.Foundations.DrawWindowCount
public import TlsAuthentication.Foundations.SignExactSelector
public import TlsAuthentication.Foundations.CompiledPolicy
import all TlsAuthentication.Foundations.SessionUnion

/-!
# An approximate reduction for signed omissions

A fixed pair of programs need not win pointwise. The original price
leaves an entire hash charge for their *combined* miss probability.
Measure both kinds of error on the joint law from the generator game.
-/

namespace TlsAuthentication.Foundations.Origins.TranscriptReplay
open Targets Composition Experiment Circuit Spec.TlsConn Generator
open Targets.Recorder (instrument actual)
open Dictionary (Hit)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker} {r : Recorder}

@[expose] public noncomputable def loss (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (c p : Oracle.Player) : Rat :=
  (joint d q).probability (fun x => Hit d q a SignedOmission x.1 ∧
    ¬ outcome d plan en c false x) +
  (joint d q).probability (fun x => outcome d plan en c true x ∧ ¬ TranscriptHash.Win x.2.1 p)

public theorem approximate (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (a : d.Attacker) {c p : Oracle.Player}
    (hc : Oracle.Eligible q.generator c) (hp : Oracle.Eligible (q.limits 1) p) :
    d.law.probability (Hit d q a SignedOmission) ≤
      e.generator + e.hash + loss d plan en q a c p := by
  let law := joint d q
  let real := outcome d plan en c false
  let ideal := outcome d plan en c true
  let win := fun x : Trial Ω => TranscriptHash.Win x.2.1 p
  let hit := fun x : Trial Ω => Hit d q a SignedOmission x.1
  have gap : law.probability real ≤ law.probability ideal + e.generator :=
    (gen _ _ _ (product env) c hc).1
  have upper : law.probability win ≤ e.hash :=
    hash _ _ _ (nonce_uniform d.law (q.draws - 32)) p hp
  have before := law.probability_le_add (P := hit) (Q := real)
    (Bad := fun x => hit x ∧ ¬ real x) (fun _ _ no yes =>
      Classical.byContradiction fun miss => no ⟨yes,miss⟩)
  have after := law.probability_le_add (P := ideal) (Q := win)
    (Bad := fun x => ideal x ∧ ¬ win x) (fun _ _ no yes =>
      Classical.byContradiction fun miss => no ⟨yes,miss⟩)
  have le := Rat.le_trans after (Rat.add_le_add_right.mpr upper)
  have total := Rat.le_trans before (Rat.add_le_add_right.mpr
    (Rat.le_trans gap (Rat.add_le_add_right.mpr le)))
  rw [← (product env).2.1 (Hit d q a SignedOmission)]
  refine Rat.le_trans total ?_
  apply (fun {x y : Rat} (eq : x = y) => show x ≤ y from eq ▸ Rat.le_refl)
  unfold loss
  dsimp only [law,win,hit,real,ideal]
  ac_rfl

public theorem counted (env : Conditional.Environment d plan en q)
    (first : generatorWork d plan en q a ≤ q.work) (second : hashWork d q a ≤ q.work) :
    Counted d plan en q e (instrument actual) a SignedOmission (e.generator + 2 * e.hash) := by
  obtain ⟨c,p,size,cost,cover,reject,win⟩ := both env a
  exact .inr ⟨Rat.le_refl,c,⟨size.1,Nat.le_trans size.2 first⟩,reject,
    fun u hu => TwoSlices.one (.inr ⟨p,⟨cost.1,Nat.le_trans cost.2 second⟩,win u hu⟩),cover⟩

public structure Excess (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) : Prop where
  mass : e.generator + 2 * e.hash < d.law.probability (Hit d q a SignedOmission)
  outside : ¬ Counted d plan en q e (instrument actual) a SignedOmission (e.generator + 2 * e.hash)
  charges : q.work < generatorWork d plan en q a ∨ q.work < hashWork d q a
  errors : ∀ c p, Oracle.Eligible q.generator c → Oracle.Eligible (q.limits 1) p →
    e.hash < loss d plan en q a c p

public theorem omission_or_excess (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash) :
    OmissionEstimate d (instrument actual) q e ∨ ∃ a, Excess d plan en q e a := by
  by_cases good : OmissionEstimate d (instrument actual) q e
  · exact .inl good
  right
  apply Classical.byContradiction
  intro none
  apply good
  intro a
  apply Classical.byContradiction
  intro high
  have outside : ¬ Counted d plan en q e (instrument actual) a SignedOmission
      (e.generator + 2 * e.hash) := fun c =>
    high (c.bound env (Recorder.actual_recording d env.clock env.framing) gen hash)
  apply none
  refine ⟨a,Rat.not_le.mp high,outside,?_,?_⟩
  · by_cases fit : generatorWork d plan en q a ≤ q.work
    · exact .inr (Nat.lt_of_not_ge fun fit' => outside (counted env fit fit'))
    · exact .inl (Nat.lt_of_not_ge fit)
  · intro c p hc hp
    apply Rat.not_le.mp
    intro paid
    apply high
    refine Rat.le_trans (approximate env gen hash a hc hp) ?_
    rw [show (2:Rat) = 1+1 by decide +kernel,Rat.add_mul,Rat.one_mul,← Rat.add_assoc]
    exact Rat.add_le_add_left.mpr paid

public theorem Excess.calibrated (high : Excess d plan en Calibration.resources Calibration.errors a)
    (env : Conditional.Environment d plan en Calibration.resources) :
    let P := Hit d Calibration.resources a SignedOmission
    let N := ServiceMass.width plan en
    2^(8*N-64) < (ServiceMass.tapes d plan P).length ∧
    2^(8*N+64) < (ServiceMass.rows d plan en P).length ∧
    ∀ width, (∀ u, d.law.support u → (Probe.aux d plan en u).length = width) →
      ∀ start, start + 13 ≤ 32 →
      2^40 < (Window.observed d Calibration.resources a SignedOmission start 13).length := by
  have counts := ServiceMass.calibrated env (by decide +kernel) high.mass
  exact ⟨counts.1 env.cost.size.sessions.1,counts.2,
    fun _ layout _ inside => Window.many env layout high.outside inside⟩

end TlsAuthentication.Foundations.Origins.TranscriptReplay
