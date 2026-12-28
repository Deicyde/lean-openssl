module

public import TlsAuthentication.Foundations.SessionChannel
public import TlsAuthentication.Contract

/-!
# Composing the session games on a joint probability space

The remaining construction has no numerical advantage parameters. It
requires a joint sampling of the tapes, eligible players chosen independently
of their own challenges, and inclusions of the corresponding test events.
There is no assumption about the frequency of divergence or of peer matches.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Spec.TlsConn

variable {Ω S Ξ : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {r : Recorder} {q : Resources} {e : Advantages}

@[expose] public def HashCase (law : Law Ξ) (q : Resources) (H : Ξ → Prop) : Prop :=
  ∃ c : Oracle.Challenge law (q.limits 1) 32, ∀ x, law.support x →
    H x → c.event (fun p nonce => TranscriptHash.Win nonce p) x

public theorem hash_case_bound {law : Law Ξ} {P : Ξ → Prop}
    (sim : HashCase law q P) (hash : TranscriptHashSecurity (q.limits 1) e.hash) :
    law.probability P ≤ e.hash := by
  obtain ⟨c, covers⟩ := sim
  have win := c.bound (fun p nonce => TranscriptHash.Win nonce p)
    (hash _ law c.tape c.uniform)
  have first := law.probability_le_add (P := P) (Bad := fun _ => False)
    (Q := c.event (fun p nonce => TranscriptHash.Win nonce p))
    (fun x hx _ => covers x hx)
  rw [law.probability_false, Rat.add_zero] at first
  exact Rat.le_trans first win

/-- Slots, offers, suites and groups are charged before observing which
attempt succeeded. No independence between branches is required. -/
@[expose] public def IdealCases (law : Law Ξ) (q : Resources) (slots tests : Nat)
    (P : Ξ → Prop) : Prop :=
  ∃ H C : Nat → Ξ → Prop,
    (∀ x, law.support x → P x →
      (∃ i, i < 2 ∧ H i x) ∨ (∃ i, i < 12 * slots * (q.shares + 1) ∧ C i x)) ∧
    (∀ i, i < 2 → HashCase law q (H i)) ∧
    ∀ i, i < 12 * slots * (q.shares + 1) →
      ∃ branch : Branch law q, branch.Covers (C i) tests

public theorem ideal_cases_bound {law : Law Ξ} {slots tests : Nat} {P : Ξ → Prop}
    (sim : IdealCases law q slots tests P)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    law.probability P + e.generator ≤ sessionCost e slots q.shares tests := by
  obtain ⟨H, C, cover, hashes, channels⟩ := sim
  refine session_union law P H C e slots q.shares tests cover
    (fun i hi => hash_case_bound (e := e) (hashes i hi) hash) ?_
  intro i hi
  obtain ⟨b, link⟩ := channels i hi
  exact b.bound (e := e) link exchange schedule finished record

/-- The reduction must realize the simulations on a common extension of
the experiment, preserving the complete original marginal. In particular
an attacker cannot be chosen after seeing any of the samples. -/
@[expose] public def SessionCircuits (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) : Prop :=
  ∀ a : d.Attacker, ∃ (Ξ : Type) (law : Law Ξ) (project : Ξ → Ω) (tape : Ξ → Bytes)
    (tester : Oracle.Player),
    Generator.Product d.law law project tape q.generator.bytesPerPart ∧
    Oracle.Eligible q.generator tester ∧
    (∀ x, law.support x → ¬ Meter.Overrun d q.draws a (project x) →
      d.game.AtFlight r a Divergence (project x) →
      Generator.Test d plan en (project x) tester false (tape x)) ∧
    IdealCases law q plan.slots (attempts d.limits)
      (fun x => Generator.Test d plan en (project x) tester true (tape x))

public theorem divergence_of_circuits (sim : SessionCircuits d plan en q r)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) (a : d.Attacker) :
    d.law.probability (d.game.AtFlight r a Divergence) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) +
        worst d (Meter.Overrun d q.draws) := by
  obtain ⟨Ξ, law, project, tape, tester, joint, eligible, real, ideal⟩ := sim a
  have step := (gen law project tape joint tester eligible).1
  have paid := Rat.le_trans step (ideal_cases_bound (e := e) ideal hash exchange schedule finished record)
  have over := Conditional.le_worst d (Meter.Overrun d q.draws) a
  rw [← joint.2.1] at over ⊢
  refine Rat.le_trans (law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr paid) (Rat.add_le_add_left.mpr over))
  exact fun x hx within hit => real x hx within hit

public theorem session_of_circuits (env : Conditional.Environment d plan en q)
    (sim : SessionCircuits d plan en q r)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) :
    d.game.SessionBound r (budget d v plan q e) :=
  session_bound env.server env.coins r v q e
    (divergence_of_circuits (e := e) sim gen hash exchange schedule finished record)

end TlsAuthentication.Foundations.Origins
