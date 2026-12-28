module

public import TlsAuthentication.Foundations.AuthGeneralUniform
public import TlsAuthentication.Foundations.SignGeneralImplementation
public import TlsAuthentication.Foundations.ReplayResidual
public import TlsAuthentication.Foundations.DrawCases

/-!
# From evaluation of the semantic functions to the original game players

The relations below specify only circuit behavior on reachable inputs.
They carry the original bit and query charges. No deployment or global
existence assumption is added here.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {r : Recorder} {e : Advantages}

namespace Authority.Stream

@[expose] public def Compiled (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) : Prop :=
  ∃ c : Oracle.Instruction, c.size ≤ q.work ∧
    ∀ ω, d.law.support ω → ∀ body, EdgeRow d plan en q a z i ω body →
      let input := authorityInput d.game en.book ω
      (Oracle.eval c input).left = answer d plan en a z (wire input) i

public theorem Compiled.covers {z : Advice d} {i : Nat}
    (impl : Compiled d plan en q a z i) (env : Conditional.Environment d plan en q) :
    CoversRows d plan en q a z i := by
  obtain ⟨c,work,correct⟩ := impl
  refine ⟨⟨[],c⟩,⟨Nat.le_refl _,by change 0 + c.size ≤ q.work; rwa [Nat.zero_add]⟩,?_⟩
  intro ω hw body hit
  have out := correct ω hw body hit
  obtain ⟨⟨fixed,_,view,done,yes,last,t,b,w,cap,rfl⟩,_,good⟩ := hit
  change (en.book ω).Forgery (Oracle.eval c (authorityInput d.game en.book ω)).left
  rw [out,answer_exact env hw fixed done yes cap]
  exact good

end Authority.Stream

namespace Signatures.Order
open Targets.Recorder

@[expose] public def Compiled (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) : Prop :=
  ∃ p : Oracle.Player,
    (p.queries.map Oracle.Instruction.size).sum + p.final.size ≤ q.work ∧
    p.queries.length = a.val.length ∧
    ∀ ω, d.law.support ω → Cell d plan (instrument actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      ∀ i c, (p.queries ++ [p.final])[i]? = some c →
      Oracle.eval c (feed d plan a ω x i) =
        policy d plan a z i (wire (feed d plan a ω x i))

public theorem Compiled.covers {z : Advice d} (impl : Compiled d plan q a z)
    (env : Conditional.Environment d plan en q)
    (includeRows : ∀ ω, d.law.support ω → Cell d plan r q a z ω →
      Required d (instrument actual) q a ω) :
    Covers d plan en q r a z := by
  obtain ⟨p,work,shape,correct⟩ := impl
  obtain ⟨order,player,eligible,ok⟩ := policy_covers env p work shape correct
  exact ⟨order,player,eligible,fun ω hw h => ok ω hw ⟨h.1,includeRows ω hw h⟩⟩

public theorem Compiled.actual_covers {z : Advice d} (impl : Compiled d plan q a z)
    (env : Conditional.Environment d plan en q) :
    Covers d plan en q (instrument actual) a z :=
  impl.covers env (fun _ _ h => h.2)

end Signatures.Order

namespace Origins

public theorem transcript_cases (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (sig : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (rest : Signatures.Residual d plan en q (Recorder.instrument Recorder.actual) e.signature)
    (other : OtherOmissions d plan en q e)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (pki : d.game.AuthorizationBound r (budget d v plan q e)) :
    d.game.TranscriptBound r (budget d v plan q e) := by
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.transcript_bound_independent full.all hr.all full.records hr.records _).mp
  exact transcript_of_new env.server
    ((d.game.authorization_bound_independent hr.all full.all _).mp pki)
    (Signatures.new_or_meter env sig rest) (omission_cases env gen hash other)

public theorem session_strategies (env : Conditional.Environment d plan en q)
    (hr : Recording d r)
    (rest : sessionCost e plan.slots q.shares (attempts d.limits) < 1 →
      ∀ a, ¬ WithinList d plan en q r e a →
        ¬ Generator.Counted d plan en q e r a Divergence
          (sessionCost e plan.slots q.shares (attempts d.limits)) →
        ChannelTest d plan en q r a)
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
  by_cases paid : Generator.Counted d plan en q e r a Divergence
      (sessionCost e plan.slots q.shares (attempts d.limits))
  · exact session_counted env hr gen hash paid
  exact (rest (Rat.not_le.mp large) a small paid).bound gen hash exchange schedule finished record

end Origins
end TlsAuthentication.Foundations
