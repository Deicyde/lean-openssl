module

public import TlsAuthentication.Foundations.GenMeterBridge
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-! # A fixed case with excess mass

After the generator and hash comparisons, a violation forces a single
slot, share window, group and suite with mass exceeding twice its game
allowance. Every valid exchange to schedule bridge fails on that same
case, even if the programs for different cases are unrelated.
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
open Spec.Tlsext Spec.Tls13
open Origins.ShareExact (Success)
variable {k i j off : Nat} {x : Draw Ω} {group : NamedGroup} {s : Suite} {f δ : Rat}
open Origins.ShareExact (channel success_gap digest_room accepts advice extracted)
open Origins.SessionProduct (scheduleWidth schedule_width Compiler EligiblePlayer outside slice)
attribute [local irreducible] Channel.exchange

variable {groups : List NamedGroup} {r : Recorder}

@[expose] public def Heavy (env : Conditional.Environment d plan en q) (a : d.Attacker)
    (e : Advantages) (δ : Rat) (groups : List NamedGroup) (k : Nat) :=
  ∃ i, ∃ lt : i < plan.slots, ∃ j, j < q.shares + 1 ∧
    ∃ group, ∃ supported : group ∈ supportedGroups, ∃ s, ∃ offer : Channel.Offered s,
    ∃ fit : offset groups j + Channel.clientWidth group ≤ q.draws,
      (∃ x, (law d.law q k).support x ∧ Active d plan en q a i (offset groups j) group s x) ∧
      perCase d e δ + perCase d e δ <
        (law d.law q k).probability (Active d plan en q a i (offset groups j) group s) ∧
      ∀ space : scheduleWidth s ≤ k, ¬ Bridge env a e lt fit offer supported space

public theorem concentrated (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (hf : 0 ≤ f) (pos : 0 ≤ δ) (price : f + δ ≤ e.exchange)
    (failure : (law d.law q k).probability (Mismatch d plan project tape) ≤
      (plan.slots : Rat) * (((q.shares + 1 : Nat) : Rat) * (f + f)))
    (game : Channel.ExtractedKey (q.limits 0) f δ)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (ok : Reproducible d en q a) (fixed : FixedGroups d groups)
    (paid : Affordable q depth base) (easy : ¬ LongHard d plan en q a k depth base)
    (fits : Fits d plan en q a (Digest d q a) (witnessed d q a))
    (excess : sessionCost e plan.slots q.shares (attempts d.limits) <
      d.law.probability (Required d q a)) : Heavy env a e δ groups k := by
  apply Classical.byContradiction
  intro no
  apply Rat.not_le.mpr excess
  refine charge (e := e) (rest := fun x => Joined d plan en q a x ∧ Residue d plan en q a x)
    env hash fits hf price failure (compare_both env gen paid easy) ?_ ?_
  · intro x hx hit
    exact (classify_both env hx hit).imp_right fun h => h.imp_right fun r => ⟨hit,r⟩
  refine six_cases (ε := perCase d e δ) plan.slots (q.shares+1)
    (fun i j => Active d plan en q a i (offset groups j)) ?_ ?_
  · rintro x hx ⟨⟨hit,rem⟩,same,other⟩
    exact locate env ok fixed hx hit ⟨rem,same,other⟩
  intro i lt j hj group supported s offer
  apply Classical.byContradiction
  intro unbounded
  have large := Rat.not_le.mp unbounded
  have live : ∃ x, (law d.law q k).support x ∧
      Active d plan en q a i (offset groups j) group s x := by
    apply Classical.byContradiction
    intro empty
    have zero := (law d.law q k).probability_of_disjoint_support
      (Active d plan en q a i (offset groups j) group s) (fun x hx h => empty ⟨x,hx,h⟩)
    rw [zero] at unbounded
    have nn := price_nonneg d errors pos
    exact unbounded (Rat.add_nonneg nn nn)
  obtain ⟨x,hx,hit⟩ := live
  exact no ⟨i,lt,j,hj,group,supported,s,offer,hit.1,⟨x,hx,hit⟩,large,
    fun _ bridge => unbounded (bridge.bound pos game schedule finished record)⟩


@[expose] public def Windows (env : Conditional.Environment d plan en q) (a : d.Attacker)
    (e : Advantages) (groups : List NamedGroup) (k : Nat) :=
  ∀ i, ∀ lt : i < plan.slots, ∀ j, j < q.shares + 1 →
    ∀ group, ∀ supported : group ∈ supportedGroups, ∀ s, ∀ offer : Channel.Offered s,
    ∀ fit : offset groups j + Channel.clientWidth group ≤ q.draws,
    (∃ x, (law d.law q k).support x ∧ Active d plan en q a i (offset groups j) group s x) →
    ∀ space : scheduleWidth s ≤ k, Bridge env a e lt fit offer supported space

public theorem session_at (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (ok : Reproducible d en q a) (fixed : FixedGroups d groups)
    (paid : Affordable q depth base) (easy : ¬ LongHard d plan en q a k depth base)
    (fits : Fits d plan en q a (Digest d q a) (witnessed d q a))
    (space : 1520 ≤ k) (windows : Windows env a e groups k) :
    d.law.probability (Required d q a) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) := by
  apply Classical.byContradiction
  intro high
  obtain ⟨f,δ,hf,pos,le,game,bad⟩ := Origins.ShareCases.product_bound env exchange
  obtain ⟨i,lt,j,hj,g,sup,s,offer,fit,live,_,no⟩ :=
    concentrated (e := e) env errors gen hash hf pos le (bad k) game schedule finished record
      ok fixed paid easy fits (Rat.not_le.mp high)
  have room := Nat.le_trans (schedule_width s offer) space
  exact no room (windows _ lt _ hj _ sup _ offer fit live room)

public theorem session_windows (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (build : ∀ a : d.Attacker, Reproducible d en q a ∧
      Fits d plan en q a (Digest d q a) (witnessed d q a) ∧
      ∃ groups, FixedGroups d groups ∧ ∃ k, 1520 ≤ k ∧
        Windows env a e groups k ∧ ∃ depth base, Affordable q depth base ∧
          ¬ LongHard d plan en q a k depth base) :
    d.game.SessionBound r (budget d v plan q e) := by
  rcases ServiceMass.session_or_excess env errors gen hash exchange schedule finished record v hr
    with settled | ⟨a,excess⟩
  · exact settled
  obtain ⟨ok,fits,groups,fixed,k,space,windows,_,_,paid,easy⟩ := build a
  exact (Rat.not_le.mpr excess.underMeter (session_at env errors gen hash exchange schedule
    finished record ok fixed paid easy fits space windows)).elim

/-- No extra assumptions on the calibration example. The exchange split
and group profile are fixed before the offending attacker is selected. -/
public theorem calibrated_session_or_heavy
    (env : Conditional.Environment d plan en Calibration.resources)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en Calibration.resources.generator e.generator)
    (hash : TranscriptHashSecurity (Calibration.resources.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (Calibration.resources.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (Calibration.resources.limits 16) e.schedule)
    (finished : FinishedSecurity (Calibration.resources.limits 1) e.finished)
    (record : RecordSecurity Calibration.resources.records e.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    let q := Calibration.resources
    d.game.SessionBound r (budget d v plan q e) ∨
      ∃ groups, FixedGroups d groups ∧ ∃ f δ, 0 ≤ f ∧ 0 ≤ δ ∧ f + δ ≤ e.exchange ∧
        Channel.ExtractedKey (q.limits 0) f δ ∧
        ∃ a : d.Attacker, ServiceMass.Excess d plan en q e a ∧
          (¬ Fits d plan en q a (Digest d q a) (witnessed d q a) ∨
            ∀ depth base, Affordable q depth base → ∀ k,
              LongHard d plan en q a k depth base ∨ Heavy env a e δ groups k) := by
  obtain ⟨groups,fixed⟩ := groups_exist env
  obtain ⟨f,δ,hf,pos,le,game,bad⟩ := Origins.ShareCases.product_bound env exchange
  rcases ServiceMass.session_or_excess env errors gen hash exchange schedule finished record v hr
    with settled | ⟨a,excess⟩
  · exact .inl settled
  refine .inr ⟨groups,fixed,f,δ,hf,pos,le,game,a,excess,?_⟩
  by_cases fits : Fits d plan en Calibration.resources a (Digest d Calibration.resources a)
      (witnessed d Calibration.resources a)
  · right
    intro depth base paid k
    by_cases hard : LongHard d plan en Calibration.resources a k depth base
    · exact .inl hard
    exact .inr (concentrated env errors gen hash hf pos le (bad k) game schedule finished record
      (meter_reproducible env (Nat.le_refl _)) fixed paid hard fits excess.underMeter)
  exact .inl fits

end TlsAuthentication.Foundations.Generator.Machine
