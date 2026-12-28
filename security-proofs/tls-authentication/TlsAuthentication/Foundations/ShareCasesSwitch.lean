module

public import TlsAuthentication.Foundations.ShareCasesChannels
public import TlsAuthentication.Foundations.ShareCasesPrice
public import TlsAuthentication.Foundations.RecordingIndependent
import all TlsAuthentication.Foundations.SessionUnion

/-!
# A joint generator switch with negotiated exchange failures removed

A single program must detect real divergence. On the independent
replacement tape, two hash cases and the channel transitions need only
account for hits outside the already bounded exchange failure event.
-/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Targets.Recorder Composition Spec.TlsConn Generator

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {a : d.Attacker} {r : Recorder}

@[expose] public def Switch (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) : Prop :=
  ∃ (n : Nat) (tester : Oracle.Player), Oracle.Eligible q.generator tester ∧
    (∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω →
      d.game.AtFlight (instrument actual) a Divergence ω →
      Test d plan en ω tester false (List.replicate q.draws 0)) ∧
    SuccessfulCases (SessionProduct.law d.law q n) q plan.slots (attempts d.limits)
      (fun x => Test d plan en (SessionProduct.project x) tester true (tape x) ∧
        ¬ Mismatch d plan SessionProduct.project tape x)

public theorem Switch.bound (sim : Switch d plan en q a) (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    d.law.probability (d.game.AtFlight (instrument actual) a Divergence) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) + worst d (Meter.Overrun d q.draws) := by
  obtain ⟨n,tester,fit,real,ideal⟩ := sim
  obtain ⟨f,g,nf,_,le,game,bad⟩ := product_bound env exchange
  have work := successful_bound (e := e) ideal hash game schedule finished record
  have joint := SessionProduct.product d.law q n (Nat.le_trans (by decide) env.cost.draws)
  have changeGame := (real_gap gen joint fit (ref := List.replicate q.draws 0)
    List.length_replicate).1
  let law := SessionProduct.law d.law q n
  let test := fun x => Test d plan en (SessionProduct.project x) tester true (tape x)
  let loss := Mismatch d plan SessionProduct.project tape
  have separate := law.probability_le_add (P := test) (Q := fun x => test x ∧ ¬ loss x)
    (Bad := loss) (fun _ _ no hit => ⟨hit,no⟩)
  have pay := Rat.le_trans changeGame (Rat.add_le_add_right.mpr separate)
  rw [Rat.add_assoc,Rat.add_comm (law.probability loss),← Rat.add_assoc] at pay
  have total := Rat.le_trans pay (Rat.le_trans (Rat.add_le_add_right.mpr work)
    (Rat.le_trans (Rat.add_le_add_left.mpr (bad n)) (charge nf le _ _ _)))
  exact Rat.le_trans (d.law.probability_le_add real) (Rat.le_trans (Rat.add_le_add_right.mpr total)
    (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))

/-- Keep the original channel reduction as an alternative. The two new
exclusions concern the already proved direct nonce and membership tests. -/
@[expose] public def RemainingPrograms (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) : Prop :=
  sessionCost e plan.slots q.shares (attempts d.limits) < 1 →
  ∀ a, ¬ WithinList d plan en q (instrument actual) e a →
    ¬ Counted d plan en q e (instrument actual) a Divergence
      (sessionCost e plan.slots q.shares (attempts d.limits)) →
    ChannelTest d plan en q (instrument actual) a ∨ Switch d plan en q a

public theorem sessions (env : Conditional.Environment d plan en q)
    (rec : Recording d r) (programs : RemainingPrograms d plan en q e)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) : d.game.SessionBound r (budget d v plan q e) := by
  have full := actual_recording d env.clock env.framing
  apply (Recording.session_bound_independent env.framing full rec).mp
  apply Origins.session_bound env.server env.coins _ v q e
  intro a
  by_cases large : 1 ≤ sessionCost e plan.slots q.shares (attempts d.limits)
  · have add := (Rat.add_le_add_left (c := sessionCost e plan.slots q.shares
        (attempts d.limits))).mpr (Conditional.worst_nonneg d (Meter.Overrun d q.draws))
    rw [Rat.add_zero] at add
    exact Rat.le_trans (d.law.probability_bounds _).2 (Rat.le_trans large add)
  by_cases small : WithinList d plan en q (instrument actual) e a
  · obtain ⟨k,width,xs,layout,work,lens,paid,hit⟩ := small
    have first := Rat.le_trans (Generator.list_bound env.cost gen layout work lens) paid
    exact Rat.le_trans (d.law.probability_le_add hit) (Rat.le_trans
      (Rat.add_le_add_right.mpr first)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  by_cases paid : Counted d plan en q e (instrument actual) a Divergence
      (sessionCost e plan.slots q.shares (attempts d.limits))
  · exact session_counted env full gen hash paid
  rcases programs (Rat.not_le.mp large) a small paid with circuit | reduced
  · exact circuit.bound gen hash exchange schedule finished record
  · exact reduced.bound env gen hash exchange schedule finished record

end TlsAuthentication.Foundations.Origins.ShareCases
