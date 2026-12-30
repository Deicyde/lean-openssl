module

public import TlsAuthentication.Foundations.GenExecPatterns
public import TlsAuthentication.Foundations.GenExecExclude
public import TlsAuthentication.Foundations.TranscriptExcess

/-! # What a violation of the original budget must evade

The first two comparisons pay for their own request schedules. Each
uses a single decision on its actual input distribution and two
independently chosen hash replays. The longer schedule removes every
fully transported fresh retry from the unresolved retry branch.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}
open Origins (sessionCost)
open Origins.ShareCases (Mismatch)
open Origins.SessionProduct (law Draw project)
open ServiceMass (Required)
open Origins (SignedOmission)
open Origins.TranscriptReplay (ObservedFields)
open Dictionary (Hit)

@[expose] public def FinalCases (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) :=
  Residue d plan en q a x ∧ ¬ Mismatch d plan project tape x ∧
    ¬ Linked d plan en q a (Digest d q a) (project x) (tape x)

public theorem session_extended (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    {k : Nat} (paid : Affordable q depth base)
    (easy : ¬ LongHard d plan en q a k depth base)
    (fits : Fits d plan en q a (Digest d q a) (witnessed d q a))
    (sim : Channels d plan q k (FinalCases d plan en q a)) :
    d.law.probability (Required d q a) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) := by
  obtain ⟨f,g,hf,_,le,game,bad⟩ := Origins.ShareCases.product_bound env exchange
  exact charge (e := e) env hash fits hf le (bad k) (compare_both env gen paid easy)
    (fun _ hx => classify_both env hx) (channel_bound (e := e) sim game schedule finished record)

/-- No full-input price premise is needed for this alternative.
Each conjunction can inspect a different set of wires. -/
public theorem omission_failure (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (bad : Origins.TranscriptReplay.Excess d plan en q e a) :
    ¬ Fits d plan en q a (Hit d q a SignedOmission) (ObservedFields d q a) ∨
    (∀ depth base, Affordable q depth base →
      Hard d plan en q a (Hit d q a SignedOmission) depth base) ∧
    ∀ pins, Separates d plan en q a (Hit d q a SignedOmission) pins →
      1225000 < Pins.cost (patterns (keys d plan en q a (Hit d q a SignedOmission)) pins) := by
  by_cases fits : Fits d plan en q a (Hit d q a SignedOmission) (ObservedFields d q a)
  · have hard : ∀ depth base, Affordable q depth base →
        Hard d plan en q a (Hit d q a SignedOmission) depth base :=
      fun _ _ paid => Classical.byContradiction fun easy =>
        Rat.not_le.mpr bad.mass (omission (e := e) env gen hash paid easy fits)
    refine .inr ⟨hard,fun pins sep => Nat.lt_of_not_ge fun small => ?_⟩
    exact projected (by decide : 0 < 15) sep (by omega : 4 *
      Pins.cost (patterns (keys d plan en q a (Hit d q a SignedOmission)) pins) ≤ 4900000)
      (hard _ _ (adaptive env.cost))
  exact .inl fits

public theorem session_failure (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (bad : ServiceMass.Excess d plan en q e a) :
    ¬ Fits d plan en q a (Digest d q a) (witnessed d q a) ∨
    ∀ depth base, Affordable q depth base → ∀ k,
      (Hard d plan en q a (Required d q a) depth base ∨
        ¬ Channels d plan q k (Unpaid d plan en q a)) ∧
      (LongHard d plan en q a k depth base ∨
        ¬ Channels d plan q k (FinalCases d plan en q a)) := by
  by_cases fits : Fits d plan en q a (Digest d q a) (witnessed d q a)
  · right
    intro depth base paid k
    constructor
    · by_cases hard : Hard d plan en q a (Required d q a) depth base
      · exact .inl hard
      exact .inr fun sim => Rat.not_le.mpr bad.underMeter
        (session (e := e) env gen hash exchange schedule finished record paid hard fits sim)
    by_cases hard : LongHard d plan en q a k depth base
    · exact .inl hard
    exact .inr fun sim => Rat.not_le.mpr bad.underMeter
      (session_extended (e := e) env gen hash exchange schedule finished record paid hard fits sim)
  exact .inl fits

end TlsAuthentication.Foundations.Generator.Machine
