module

public import TlsAuthentication.Foundations.GenExecDigest
public import TlsAuthentication.Foundations.ShareCasesSwitch
import all TlsAuthentication.Foundations.SessionUnion

/-! # Charging only the residual channel cases

The same decision pays for all the ideal branches. Remove mismatches
and digest hits before assigning any of the channel simulations.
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

@[expose] public def Unpaid (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) : Prop :=
  Remainder d plan en q a x ∧ ¬ Mismatch d plan project tape x ∧
    ¬ Linked d plan en q a (Digest d q a) (project x) (tape x)

@[expose] public def Channels (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (k : Nat) (E : Draw Ω → Prop) : Prop :=
  ∃ C : Nat → Draw Ω → Prop,
    (∀ x, (law d.law q k).support x → E x →
      ∃ i, i < 12 * plan.slots * (q.shares + 1) ∧ C i x) ∧
    ∀ i, i < 12 * plan.slots * (q.shares + 1) →
      ∃ b : Origins.Branch (law d.law q k) q,
        (∀ x, (law d.law q k).support x → C i x → b.extracted false x) ∧
        Origins.ShareCases.AfterExchange b (attempts d.limits)

@[expose] public def allowance (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (e : Advantages) (dist : Rat) :=
  12 * (plan.slots : Rat) * ((q.shares + 1 : Nat) : Rat) *
    (dist + e.schedule + (2 * (attempts d.limits : Rat)) * (e.finished + e.record))

public theorem channel_bound {k : Nat} {f g : Rat} {E : Draw Ω → Prop}
    (sim : Channels d plan q k E)
    (game : Channel.ExtractedKey (q.limits 0) f g)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    (law d.law q k).probability E ≤ allowance d plan q e g := by
  obtain ⟨C,cover,next⟩ := sim
  have paid := (law d.law q k).union_bound (12 * plan.slots * (q.shares + 1)) C
    (g + e.schedule + (2 * (attempts d.limits : Rat)) * (e.finished + e.record))
    (fun i hi => by
      obtain ⟨b,start,later⟩ := next i hi
      exact Rat.le_trans (Origins.event_le _ start)
        (Origins.ShareCases.distinguish (e := e) b later game schedule finished record))
  rw [Rat.natCast_mul,Rat.natCast_mul,show ((12 : Nat) : Rat) = 12 from rfl] at paid
  exact Rat.le_trans (Origins.event_le _ cover) paid

public theorem charge {k : Nat} {f g : Rat} {live rest : Draw Ω → Prop}
    (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (fits : Fits d plan en q a (Digest d q a) (witnessed d q a))
    (hf : 0 ≤ f) (le : f + g ≤ e.exchange)
    (failure : (law d.law q k).probability (Mismatch d plan project tape) ≤
      (plan.slots : Rat) * (((q.shares + 1 : Nat) : Rat) * (f + f)))
    (moved : d.law.probability (Required d q a) ≤
      (law d.law q k).probability live + e.generator)
    (cover : ∀ x, (law d.law q k).support x → live x → Mismatch d plan project tape x ∨
      Linked d plan en q a (Digest d q a) (project x) (tape x) ∨ rest x)
    (small : (law d.law q k).probability (fun x => rest x ∧ ¬ Mismatch d plan project tape x ∧
      ¬ Linked d plan en q a (Digest d q a) (project x) (tape x)) ≤ allowance d plan q e g) :
    d.law.probability (Required d q a) ≤ sessionCost e plan.slots q.shares (attempts d.limits) := by
  let paidHash := fun x : Draw Ω => Linked d plan en q a (Digest d q a) (project x) (tape x)
  have part : (law d.law q k).probability (fun x => live x ∧ ¬ Mismatch d plan project tape x) ≤
      2 * e.hash + allowance d plan q e g := by
    refine Origins.event_union _ ?_ (digests env hash fits k) small
    rintro x hx ⟨hit,clean⟩
    by_cases h : paidHash x
    · exact .inl h
    exact .inr ⟨((cover x hx hit).resolve_left clean).resolve_left h,clean,h⟩
  have both := Origins.event_union (law d.law q k) (P := live)
    (fun x _ yes => by
      by_cases h : Mismatch d plan project tape x
      · exact .inr h
      exact .inl ⟨yes,h⟩) part failure
  have total := Rat.le_trans moved (Rat.add_le_add_right.mpr both)
  rw [Rat.add_comm _ e.generator,← Rat.add_assoc,← Rat.add_assoc] at total
  exact Rat.le_trans total
    (Origins.ShareCases.charge (e := e) hf le plan.slots q.shares (attempts d.limits))

/-- The exact amount still to be paid on the ideal side after charging
the two hash comparisons and the exchange failure component. -/
public theorem residual (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (paid : Affordable q depth base)
    (easy : ¬ Hard d plan en q a (Required d q a) depth base)
    (fits : Fits d plan en q a (Digest d q a) (witnessed d q a))
    (high : sessionCost e plan.slots q.shares (attempts d.limits) <
      d.law.probability (Required d q a)) :
    ∃ f g, 0 ≤ f ∧ 0 ≤ g ∧ f + g ≤ e.exchange ∧ Channel.ExtractedKey (q.limits 0) f g ∧
      ∀ k, allowance d plan q e g < (law d.law q k).probability (Unpaid d plan en q a) := by
  obtain ⟨f,g,hf,hg,le,game,bad⟩ := Origins.ShareCases.product_bound env exchange
  refine ⟨f,g,hf,hg,le,game,fun k => Rat.not_le.mp ?_⟩
  intro small
  have joint := Origins.SessionProduct.product d.law q k (Nat.le_trans (by decide) env.cost.draws)
  have moved := compare env gen joint (fun _ _ h => offered_hit (T := Origins.Divergence) h)
    paid easy
  exact Rat.not_le.mpr high
    (charge (e := e) env hash fits hf le (bad k) moved (fun _ hx => classify env hx) small)

public theorem session (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (paid : Affordable q depth base)
    (easy : ¬ Hard d plan en q a (Required d q a) depth base)
    (fits : Fits d plan en q a (Digest d q a) (witnessed d q a))
    {k : Nat} (sim : Channels d plan q k (Unpaid d plan en q a)) :
    d.law.probability (Required d q a) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,_,_,game,high⟩ :=
    residual (e := e) env gen hash exchange paid easy fits (Rat.not_le.mp no)
  exact Rat.not_le.mpr (high k) (channel_bound (e := e) sim game schedule finished record)

end TlsAuthentication.Foundations.Generator.Machine
