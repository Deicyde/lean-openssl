module

public import TlsAuthentication.Foundations.GenExecPosition
import all TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-! # A single fixed comparison through a possible fresh retry

The readout can handle an initial offer irrespective of the extra
responses. Alternatively it can inspect the exact two blocks if both
are replayed by the fixed schedule. Each path uses the same program.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
variable {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
  {ys : List Reply} {cfg : Config} {c : Oracle.Instruction} {ε : Rat} {P : Ω → Prop}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

@[expose] public def both (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (u : Ω) (xs ys : List Reply) :=
  Probe.aux d plan en u ++ responses false [] (offerRow 1 xs ++ offerRow 2 ys)

@[expose] public def TwoBlocks (d : Deployment Ω S) (en : Enrollment Ω)
    (a : d.Attacker) (u : Ω) (xs ys : List Reply) : Prop :=
  ∀ v, d.law.support v → Positioned d en a u v →
    ∃ g final, (Rng.setup ⟨d.address,(d.publicInput v).epoch⟩ (d.publicInput v).cfg).run.run
      (d.host v 0) = .done g ∧
      Served d v g 0 0 (offerRow 1 xs ++ offerRow 2 ys) final

@[expose] public def RealCases (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (c : Oracle.Instruction) (u : Ω) : Prop :=
  ∃ xs, Offered d q a u xs ∧
    ((∀ tail, Oracle.guess (Oracle.eval c (Generator.sent d plan en u xs ++ tail))) ∨
      ∃ ys, ys.map Prod.fst = retrySchedule (d.publicInput u).cfg ∧
        volume (offerRow 1 xs ++ offerRow 2 ys) ≤ q.draws ∧ TwoBlocks d en a u xs ys ∧
        Oracle.guess (Oracle.eval c (both d plan en u xs ys)))

@[expose] public def IdealCases (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (c : Oracle.Instruction) (u : Ω) (bs : Bytes) : Prop :=
  let rs := extended (d.publicInput u).cfg
  ∃ g, (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩ (d.publicInput u).cfg).run.run
      (d.host u 0) = .done g ∧
    Oracle.guess (Oracle.eval c (Probe.aux d plan en u ++
      masked rs (released d u {rng := g, ideal := List.replicate q.draws 0} rs) bs))

public theorem real_cases (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (aligned : Positioned d en a u v)
    (hit : RealCases d plan en q a c u) :
    Test d plan en v (route ((extended (d.publicInput v).cfg).map Receipt.move) c)
      false (List.replicate q.draws 0) := by
  obtain ⟨xs,off,plain | ⟨ys,extra,fee,ready,yes⟩⟩ := hit
  · exact initial_obs env hu hv aligned off plain
  obtain ⟨_,_,_,_,_,_,_,_,_,demand⟩ := off
  obtain ⟨g,final,setup,run⟩ := ready v hv aligned
  refine served_exact setup run ?_ ?_ ?_
  · rwa [List.length_replicate]
  · rw [← extended_fixed env.enrollment hu hv]
    exact extended_moves demand extra
  rw [← aux_eq env.registry hu hv aligned.1 aligned.2.1]
  exact yes

public theorem extended_game {Ξ : Type} {law : Law Ξ} {project : Ξ → Ω} {coins : Ξ → Bytes}
    (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (joint : Product d.law law project coins q.generator.bytesPerPart)
    (a : d.Attacker) (room : c.size + 494181 ≤ q.work) :
    d.law.probability (RealCases d plan en q a c) ≤
      law.probability (fun x => IdealCases d plan en q c (project x) (coins x)) + ε := by
  obtain ⟨w,hw⟩ := d.law.exists_support
  have gap := (real_gap gen joint (extended_eligible env hw room)
    (ref := List.replicate q.draws 0) List.length_replicate).1
  refine Rat.le_trans (position_le env a ?_) (Rat.le_trans gap
    (Rat.add_le_add_right.mpr (Origins.event_le _ ?_)))
  · intro u v hu hv same hit
    rw [extended_fixed env.enrollment hw hv]
    exact real_cases env hu hv same hit
  intro x hx yes
  have hv := Origins.ShareCases.marginal_support joint x hx
  have len : (coins x).length = q.draws := joint.1.1 x hx
  rw [extended_fixed env.enrollment hw hv] at yes
  cases setup : (Rng.setup ⟨d.address,(d.publicInput (project x)).epoch⟩
      (d.publicInput (project x)).cfg).run.run (d.host (project x) 0) with
  | loops => simp only [Test,setup] at yes
  | done g => exact ⟨g,setup,(masked_test len setup _ c).mp yes⟩

end TlsAuthentication.Foundations.Generator.Machine
