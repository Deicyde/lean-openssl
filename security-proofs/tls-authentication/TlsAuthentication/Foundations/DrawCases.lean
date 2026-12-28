module

public import TlsAuthentication.Foundations.DrawFlight

/-! # Discharging transcript and session cases under the original prices

The same first-nonce analysis applies to every complete recorder.
The tester and the list are fixed before the sample. Neither needs a
fixed location for the first connect.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {r : Recorder} {a : d.Attacker}

namespace Generator
variable {T : PublicInput → History → Spec.TlsConn.State → Wire → Flight → Prop} {price : Rat}

@[expose] public def Counted (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (r : Recorder) (a : d.Attacker)
    (T : PublicInput → History → Spec.TlsConn.State → Wire → Flight → Prop) (price : Rat) : Prop :=
  (∃ (width : Nat) (xs : List Bytes),
    (∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width) ∧
    Match.budget 1 width xs.length ≤ q.work ∧ (∀ bs ∈ xs, bs.length = 32) ∧
    (xs.length : Rat) / 256^32 + e.generator ≤ price ∧
    CoversFlight d plan en q r a T (fun _ bs => bs ∈ xs)) ∨
  (e.generator + 2 * e.hash ≤ price ∧ ∃ c,
    Oracle.Eligible q.generator (detector c) ∧
    (∀ ω, d.law.support ω → ¬ Oracle.guess (Oracle.eval c (Probe.aux d plan en ω ++ [false]))) ∧
    (∀ ω, d.law.support ω → TwoSlices (q.limits 1) e.hash (reads c (Probe.aux d plan en ω))) ∧
    CoversFlight d plan en q r a T (reads c))

public theorem Counted.bound (known : Counted d plan en q e r a T price)
    (env : Conditional.Environment d plan en q) (hr : Recording d r)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash) :
    d.law.probability (fun ω => ¬ Meter.Overrun d q.draws a ω ∧ d.game.AtFlight r a T ω) ≤ price := by
  rcases known with ⟨_,_,layout,work,lens,paid,cover⟩ | ⟨paid,c,work,reject,slices,cover⟩
  · exact Rat.le_trans (capture_le env hr cover)
      (Rat.le_trans (captured_list env gen a layout work lens) paid)
  · exact Rat.le_trans (capture_le env hr cover)
      (Rat.le_trans (captured_detector env gen hash a c work reject slices) paid)

end Generator

namespace Origins
open Generator

/-- One adaptive tester need only be implemented outside the cases
handled by a direct readout. On the real side one fixed tape suffices. -/
@[expose] public def OtherOmissions (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) : Prop :=
  ∀ a, ¬ Counted d plan en q e (Recorder.instrument Recorder.actual) a SignedOmission
    (e.generator + 2 * e.hash) →
  ∃ p, Oracle.Eligible q.generator p ∧
    (∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω → DrawOmission d a ω →
      Test d plan en ω p false (List.replicate q.draws 0)) ∧
    ∀ ω, d.law.support ω → ∀ suffix : Bytes, suffix.length = q.draws - 32 →
      TwoSlices (q.limits 1) e.hash (fun nonce => Test d plan en ω p true (nonce ++ suffix))

public theorem others_of_programs
    (programs : OmissionPrograms d plan en q e.hash) : OtherOmissions d plan en q e := by
  intro a _
  obtain ⟨p,fit,real,ideal⟩ := programs a
  exact ⟨p,fit,fun ω hw good hit => real ω hw good hit _ List.length_replicate,ideal⟩

public theorem omission_cases (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (rest : OtherOmissions d plan en q e) :
    OmissionEstimate d (Recorder.instrument Recorder.actual) q e := by
  intro a
  by_cases direct : Counted d plan en q e (Recorder.instrument Recorder.actual) a SignedOmission
      (e.generator + 2 * e.hash)
  · exact direct.bound env (Recorder.actual_recording d env.clock env.framing) gen hash
  obtain ⟨p,fits,real,ideal⟩ := rest a direct
  let n := q.draws - 32
  let law := trialLaw d.law n
  have width : 32 ≤ q.draws := Nat.le_trans (by decide) env.cost.draws
  have split : 32 + n = q.draws := Nat.add_sub_of_le width
  have joint : Product d.law law Prod.fst tape q.generator.bytesPerPart := by
    change Product _ _ _ _ q.draws
    exact split ▸ trial_product d.law n
  have hybrid := (real_gap gen joint fits (ref := List.replicate q.draws 0) List.length_replicate).1
  have first := d.law.probability_le_add
    (P := fun ω => ¬ Meter.Overrun d q.draws a ω ∧
      d.game.AtFlight (Recorder.instrument Recorder.actual) a SignedOmission ω)
    (Q := fun ω => Test d plan en ω p false (List.replicate q.draws 0))
    (Bad := fun _ => False) (fun ω hw _ hit => real ω hw hit.1
      ((draw_omission_iff env a hw).mpr hit.2))
  rw [d.law.probability_false,Rat.add_zero] at first
  rw [Rat.add_comm] at hybrid
  exact Rat.le_trans first (Rat.le_trans hybrid (Rat.add_le_add_left.mpr
    (slice_bound d.law n hash
      (fun ω suffix nonce => Test d plan en ω p true (nonce ++ suffix)) ideal)))

public theorem session_counted (env : Conditional.Environment d plan en q)
    (hr : Recording d r) (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (known : Counted d plan en q e r a Divergence
      (sessionCost e plan.slots q.shares (attempts d.limits))) :
    d.law.probability (d.game.AtFlight r a Divergence) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) + worst d (Meter.Overrun d q.draws) := by
  refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.le_trans
    (Rat.add_le_add_right.mpr (known.bound env hr gen hash))
    (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  exact fun _ _ good hit => ⟨good,hit⟩

end Origins
end TlsAuthentication.Foundations
