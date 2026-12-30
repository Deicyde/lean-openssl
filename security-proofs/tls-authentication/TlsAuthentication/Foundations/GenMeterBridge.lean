module

public import TlsAuthentication.Foundations.GenMeterSwitch
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-! # Connecting the actual shares to the schedule

State the two player checks on their actual arguments. The first
receives the selected shares and extracted key. The second receives
only answers from expansion. Neither check gets a captured execution
as an extra argument to its oracle program.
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


@[expose] public def Bridge (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (e : Advantages) (lt : i < plan.slots)
    (fit : off + Channel.clientWidth group ≤ q.draws)
    (offer : Channel.Offered s) (supported : group ∈ supportedGroups)
    (space : scheduleWidth s ≤ k) : Prop :=
  ∃ (choose : Origins.ShareExact.Advice d → EligiblePlayer (q.limits 0))
    (expand : Compiler Ω (q.limits 16)),
    let joint := law d.law q k
    let b := channel env.coins (Nat.le_trans (by decide) env.cost.draws) lt fit offer supported
      space choose expand
    let yes := Success (d := d) (q := q) plan en i off s group choose
    Later b (attempts d.limits) ∧
      lost joint (Active d plan en q a i off group s) (yes false) +
        lost joint (yes true) (b.expanded false) ≤ perCase d e 0

private theorem no_loss {Ξ : Type} {joint : Law Ξ} {A B : Ξ → Prop}
    (imp : ∀ x, joint.support x → A x → B x) : lost joint A B = 0 := by
  rw [lost, ← joint.probability_false]
  exact joint.probability_congr fun x hx =>
    ⟨fun h => h.2 (imp x hx h.1),False.elim⟩

public theorem bridge_of_tests
    (env : Conditional.Environment d plan en q) (errors : e.Nonnegative)
    (lt : i < plan.slots) (fit : off + Channel.clientWidth group ≤ q.draws)
    (offer : Channel.Offered s) (supported : group ∈ supportedGroups) (space : scheduleWidth s ≤ k)
    (choose : Origins.ShareExact.Advice d → EligiblePlayer (q.limits 0))
    (expand : Compiler Ω (q.limits 16))
    (read : ∀ x, (law d.law q k).support x → ∀ client server raw,
      Selection d plan en q a i off group s x client server raw →
      accepts (choose (Origins.ShareExact.advice d plan en i off s group x)).val
        client server (extracted s raw))
    (simulate : ∀ x, (law d.law q k).support x → ∀ client server raw,
      Channel.exchange group (Origins.ShareExact.input d i off group x) = some (client,server,raw) →
      ∀ key : s.hash.Digest,
      accepts (choose (Origins.ShareExact.advice d plan en i off s group x)).val
        client server key.toList →
      Oracle.guess (Oracle.run (expand (outside 0 (scheduleWidth s) x)).val []
        (Channel.expandStep s key false) {coins := (slice 0 (scheduleWidth s) x).drop s.hash.L}).2)
    (tail : Later (channel env.coins (Nat.le_trans (by decide) env.cost.draws) lt fit
      offer supported space choose expand) (attempts d.limits)) :
    Bridge env a e lt fit offer supported space := by
  refine ⟨choose,expand,tail,?_⟩
  have width : 32 ≤ q.draws := Nat.le_trans (by decide) env.cost.draws
  have first : lost (law d.law q k) (Active d plan en q a i off group s)
      (Success plan en i off s group choose false) = 0 := by
    apply no_loss
    rintro x hx ⟨_,client,server,raw,found⟩
    exact ⟨client,server,raw,found.2.2.1,read x hx _ _ _ found⟩
  have second : lost (law d.law q k) (Success plan en i off s group choose true)
      ((channel env.coins width lt fit offer supported space choose expand).expanded false) = 0 := by
    apply no_loss
    intro x hx hit
    obtain ⟨l,r,raw,key,done,ok,_,meaning⟩ := Origins.ShareExact.aligned_tests env.coins
      width lt fit offer supported space choose expand hx hit
    exact (meaning false).mpr (simulate x hx _ _ _ done key ok)
  rw [first,second,Rat.zero_add]
  exact price_nonneg d errors Rat.le_refl

public theorem Bridge.bound
    {env : Conditional.Environment d plan en q}
    {lt : i < plan.slots} {fit : off + Channel.clientWidth group ≤ q.draws}
    {offer : Channel.Offered s} {supported : group ∈ supportedGroups} {space : scheduleWidth s ≤ k}
    (ok : Bridge env a e lt fit offer supported space) (pos : 0 ≤ δ)
    (game : Channel.ExtractedKey (q.limits 0) f δ)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    (law d.law q k).probability (Active d plan en q a i off group s) ≤
      perCase d e δ + perCase d e δ := by
  obtain ⟨choose,expand,tail,miss⟩ := ok
  have larger : perCase d e 0 ≤ perCase d e δ :=
    Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr pos)
  exact Rat.le_trans (selected_bound (a := a) (e := e) env.coins
    (Nat.le_trans (by decide) env.cost.draws) lt fit offer supported space choose expand
    game schedule finished record tail)
    (Rat.add_le_add_left.mpr (Rat.le_trans miss larger))

end TlsAuthentication.Foundations.Generator.Machine
