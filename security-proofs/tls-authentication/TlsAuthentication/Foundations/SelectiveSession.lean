module

public import TlsAuthentication.Foundations.FirstNonceBound
public import TlsAuthentication.Foundations.OmissionPrograms
public import TlsAuthentication.Foundations.SessionProductExpand
public import TlsAuthentication.Foundations.SessionBridge

/-!
# Selective use of the session hybrids

Each fixed network program may be handled by a single charged nonce
membership test, an arbitrary session simulation, or the unit bound.
Only the second case needs key exchange, schedule and record players.
All three cases pay the original session price.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {r : Recorder}

@[expose] public def ListPath (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (allowed : Nat → Prop) : Prop :=
  ∃ (k width : Nat) (xs : List Bytes),
    (∀ ω, d.law.support ω → (Generator.Probe.aux d plan en ω).length = width) ∧
    Generator.Match.budget k width xs.length ≤ q.work ∧
    (∀ bs ∈ xs, bs.length = 32) ∧ allowed xs.length ∧
    ∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω → P ω → Generator.InList d k xs ω

public theorem omission_of_list (env : Conditional.Environment d plan en q)
    {ε : Rat} (lists : ∀ a, ListPath d plan en q a (DrawOmission d a)
      (fun n => (n : Rat) ≤ ε * 256^32)) : OmissionPrograms d plan en q ε := by
  intro a
  obtain ⟨k,width,xs,layout,work,lens,paid,matchList⟩ := lists a
  refine ⟨Generator.Match.player k width xs,Generator.Match.eligible env.cost work,?_,?_⟩
  · intro ω hw within bad tape long
    obtain ⟨bs,mem,req⟩ := matchList ω hw within bad
    exact Generator.Match.real req (layout ω hw)
      (Nat.le_trans (by decide) (long.symm ▸ env.cost.draws : 4096 ≤ tape.length)) mem
  · intro ω hw s _
    refine .one (.inl ⟨xs,paid,?_⟩)
    intro nonce len hit
    have yes := Generator.Match.ideal (layout ω hw)
      (show 32 ≤ (nonce ++ s).length by rw [List.length_append,len]; omega) lens hit
    rwa [List.take_left' len] at yes

@[expose] public def ChannelTest (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) (a : d.Attacker) : Prop :=
  ∃ (Ξ : Type) (law : Law Ξ) (project : Ξ → Ω) (tape : Ξ → Bytes)
    (tester : Oracle.Player),
    Generator.Product d.law law project tape q.generator.bytesPerPart ∧
    Oracle.Eligible q.generator tester ∧
    (∀ x, law.support x → ¬ Meter.Overrun d q.draws a (project x) →
      d.game.AtFlight r a Divergence (project x) →
      Generator.Test d plan en (project x) tester false (tape x)) ∧
    IdealCases law q plan.slots (attempts d.limits)
      (fun x => Generator.Test d plan en (project x) tester true (tape x))

public theorem ChannelTest.bound {a : d.Attacker} (sim : ChannelTest d plan en q r a)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    d.law.probability (d.game.AtFlight r a Divergence) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) +
        worst d (Meter.Overrun d q.draws) := by
  obtain ⟨Ξ, law, project, tape, tester, joint, eligible, real, ideal⟩ := sim
  have step := (gen law project tape joint tester eligible).1
  have paid := Rat.le_trans step (ideal_cases_bound (e := e) ideal hash exchange schedule finished record)
  have over := Conditional.le_worst d (Meter.Overrun d q.draws) a
  rw [← joint.2.1] at over ⊢
  refine Rat.le_trans (law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr paid) (Rat.add_le_add_left.mpr over))
  exact fun x hx within hit => real x hx within hit

@[expose] public def WithinList (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) (e : Advantages) (a : d.Attacker) : Prop :=
  ListPath d plan en q a (d.game.AtFlight r a Divergence) (fun n =>
    (n : Rat) / 256^32 + e.generator ≤ sessionCost e plan.slots q.shares (attempts d.limits))

/-- A simulator is only required for programs outside the counted cases.
It need only exist at the same games and same deployment. -/
@[expose] public def SessionRest (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) (e : Advantages) : Prop :=
  sessionCost e plan.slots q.shares (attempts d.limits) < 1 →
  ∀ a, ¬ WithinList d plan en q r e a → ChannelTest d plan en q r a

public theorem rest_of_programs (env : Conditional.Environment d plan en q)
    (build : SessionProduct.Programs d plan en q r) : SessionRest d plan en q r e :=
  fun _ a _ => SessionProduct.circuits (Nat.le_trans (by decide) env.cost.draws) build a

public theorem session_of_rest (env : Conditional.Environment d plan en q)
    (rest : SessionRest d plan en q r e)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) :
    d.game.SessionBound r (budget d v plan q e) := by
  apply session_bound env.server env.coins r v q e
  intro a
  by_cases large : 1 ≤ sessionCost e plan.slots q.shares (attempts d.limits)
  · have add := (Rat.add_le_add_left (c := sessionCost e plan.slots q.shares
        (attempts d.limits))).mpr (Conditional.worst_nonneg d (Meter.Overrun d q.draws))
    rw [Rat.add_zero] at add
    exact Rat.le_trans (d.law.probability_bounds _).2 (Rat.le_trans large add)
  by_cases small : WithinList d plan en q r e a
  · obtain ⟨k,width,xs,layout,work,lens,paid,hit⟩ := small
    have first := Rat.le_trans (Generator.list_bound env.cost gen layout work lens) paid
    exact Rat.le_trans (d.law.probability_le_add hit) (Rat.le_trans
      (Rat.add_le_add_right.mpr first)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  exact (rest (Rat.not_le.mp large) a small).bound gen hash exchange schedule finished record

end TlsAuthentication.Foundations.Origins
