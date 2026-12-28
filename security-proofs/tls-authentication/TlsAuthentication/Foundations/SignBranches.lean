module

public import TlsAuthentication.Foundations.SignCredit
import all TlsAuthentication.Foundations.TranscriptBound
import all TlsAuthentication.Foundations.SessionUnion

/-!
# Separate, independently charged uses of signing security

The signature conclusion uses only binding captures. Transcript binding
uses only nonbinding captures. Each may use a different program and a
different reordering of the signing tapes. No common bound on their
union is needed.
-/

namespace TlsAuthentication.Foundations.Signatures.Credit
open Targets Composition Experiment Circuit Spec.TlsConn Origins
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker} {r : Recorder}
  {v : VerifiedImplementation d.address} {flag : Bool}

public theorem binding_event (d : Deployment Ω S) (a : d.Attacker) :
    d.game.AtFlight (instrument actual) a (fun p h _ b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ ¬ Prior h w) = FreshMessage d a false := by
  funext u
  apply propext
  constructor
  · rintro ⟨v,run,yes,fresh,last,t,b,w,cap,bound,rest⟩
    exact ⟨v,run,yes,fresh,last,t,b,w,cap,cap.binding_iff.mp bound,rest⟩
  · rintro ⟨v,run,yes,fresh,last,t,b,w,cap,ordinary,rest⟩
    exact ⟨v,run,yes,fresh,last,t,b,w,cap,cap.binding_iff.mpr ordinary,rest⟩

public theorem fresh_le (d : Deployment Ω S) (q : Resources) (a : d.Attacker) (flag : Bool) :
    d.law.probability (FreshMessage d a flag) ≤ d.law.probability (Need d q a flag) +
      worst d (Meter.Overrun d q.draws) := by
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a))
  exact fun _ _ within h => ⟨within,h⟩

/-- An exact comparison for the signature branch, without charging
omitted transcripts. -/
public theorem signature (env : Conditional.Environment d plan en q)
    (v : VerifiedImplementation d.address) (recOK : Recording d r)
    (paid : ∀ a, d.law.probability (Need d q a false) ≤ e.signature) :
    d.game.SignatureBound r (budget d v plan q e) := by
  apply Signatures.transfer secret_agreement env.clock env.framing recOK
  intro a
  rw [binding_event]
  exact Rat.le_trans (fresh_le d q a false) (Rat.add_le_add_right.mpr (paid a))

/-- Smallest part of the fresh-message simulation used by the
transcript estimate. Signed old messages stay in their own branch. -/
public theorem transcript (env : Conditional.Environment d plan en q)
    (pki : d.game.AuthorizationBound r (budget d v plan q e)) (recOK : Recording d r)
    (paid : ∀ a, d.law.probability (Need d q a true) ≤ e.signature)
    (older : OmissionEstimate d (instrument actual) q e) :
    d.game.TranscriptBound r (budget d v plan q e) := by
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.transcript_bound_independent full.all recOK.all full.records recOK.records _).mp
  apply (d.game.transcript_bound_iff _ _).mpr
  intro a
  have ca := (d.game.authorization_bound_independent recOK.all full.all _).mp pki a
  let allowed := d.game.AtFlight (instrument actual) a fun p _ _ b w =>
    b.sentinel = true ∧ p.Allows p.cfg.host w.key
  let meter := Meter.Overrun d q.draws a
  have chargeNew : d.law.probability (fun u => meter u ∨ FreshMessage d a true u) ≤
      e.signature + worst d (Meter.Overrun d q.draws) := by
    refine Rat.le_trans (d.law.probability_le_add ?_)
      (Rat.le_trans (Rat.add_le_add_right.mpr (paid a))
        (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
    exact fun _ _ within h => ⟨within,h.resolve_left within⟩
  have rest : d.law.probability allowed ≤
      (e.generator + 2 * e.hash) + (e.signature + worst d (Meter.Overrun d q.draws)) := by
    refine Rat.le_trans (d.law.probability_le_add ?_)
      (Rat.le_trans (Rat.add_le_add_right.mpr (older a))
        (Rat.add_le_add_left.mpr chargeNew))
    rintro u hu good ⟨view,run,ok,fresh,last,t,b,w,cap,flag,grant⟩
    have prior : Prior (d.game.log a u view) w := by
      apply Classical.byContradiction
      intro no
      exact good (.inr ⟨view,run,ok,fresh,last,t,b,w,cap,flag,grant,no⟩)
    obtain ⟨op,peer,c,_,signed,key,msg⟩ := (Origins.prior_iff env.server a hu view w).mp prior
    exact ⟨fun bad => good (.inl bad),view,run,ok,fresh,last,t,b,w,cap,flag,
      grant,op,peer,c,signed,key,signed.input.symm.trans msg⟩
  change _ ≤ e.issuance + e.signature + e.generator + 2 * e.hash +
    2 * worst d (Meter.Overrun d q.draws)
  rw [← Origins.sum]
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr rest) (Rat.add_le_add_left.mpr ca))
  rintro u _ trusted ⟨view,run,ok,fresh,last,t,b,w,cap,flag⟩
  refine ⟨view,run,ok,fresh,last,t,b,w,cap,flag,?_⟩
  exact Classical.byContradiction fun denied =>
    trusted ⟨view,run,ok,fresh,last,t,b,w,cap,denied⟩

public theorem paid_or_unmatched (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) e.signature)
    (flag : Bool) :
    (∀ a, d.law.probability (Need d q a flag) ≤ e.signature) ∨
      ∃ a, e.signature < d.law.probability (Need d q a flag) ∧
        (∃ z, Order.Synthesis.Excess d plan en q e.signature a z) ∧
        ∀ s : Strategy d plan en q, ¬ Balanced d.law (Need d q a flag) (Earned s) := by
  by_cases good : ∀ a, d.law.probability (Need d q a flag) ≤ e.signature
  · exact .inl good
  right
  apply Classical.byContradiction
  intro no
  apply good
  intro a
  apply Classical.byContradiction
  intro high
  apply no
  refine ⟨a,Rat.not_le.mp high,?_,fun s ok => high (charge env game s ok)⟩
  apply (Order.Synthesis.required_or_excess env game a).resolve_left
  exact fun low => high (Rat.le_trans (Origins.event_le _ (fun _ _ h => need_sub h)) low)

end TlsAuthentication.Foundations.Signatures.Credit
