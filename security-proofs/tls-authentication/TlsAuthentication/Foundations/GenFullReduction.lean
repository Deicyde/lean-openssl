module

public import TlsAuthentication.Foundations.GenFullCompare
public import TlsAuthentication.Foundations.GenHashAgreement
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.TranscriptObserved
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-!
# Charging sessions using complete live inputs

The transport bound supplies the exact observations to charge. For
each ideal observation matching one of them, the existing exchange,
transcript and channel bounds apply at the original prices. A fresh
retry is handled by its actual recorded replies, with no assumption
about the behavior on other host grids.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn
open Origins (sessionCost)
open Origins.ShareCases (Mismatch)
open Origins.SessionProduct (law project schedule_width)
open ServiceMass (Required)
open Spec.Tlsext
open Signatures.Order.BitsTest (Testable difficult_iff)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {k depth base : Nat} {e : Advantages}
  {groups : List NamedGroup} {r : Recorder} {f δ : Rat}

attribute [local irreducible] Channel.exchange

@[expose] public def FullRead (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (e : Advantages) :=
  FinalOnly (session_questions (a := a) env) ∧
  ∃ groups, FixedGroups d groups ∧ ∃ k, 1520 ≤ k ∧ Windows env a e groups k ∧
    ∃ depth base, Affordable q depth base ∧ Testable depth base
      (fun r : FullRow d plan en q a k => r.val.1)
        [⟨fun _ => True,fun r => r.val.2⟩]

public theorem full_windows_mass (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (pos : 0 ≤ δ) (game : Channel.ExtractedKey (q.limits 0) f δ)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (fixed : FixedGroups d groups)
    (space : 1520 ≤ k) (windows : Windows env a e groups k) :
    (law d.law q k).probability (fun x => FullJoined d plan en q a x ∧
      ¬ Mismatch d plan project tape x ∧
      ¬ Linked d plan en q a (Digest d q a) (project x) (tape x)) ≤
      allowance d plan q e δ := by
  refine six_cases (ε := perCase d e δ) plan.slots (q.shares+1)
    (fun i j => Active d plan en q a i (offset groups j)) ?_ ?_
  · rintro x hx ⟨joined,noMismatch,noLinked⟩
    have resolved := ((classify_full env hx joined).resolve_left noMismatch).resolve_left noLinked
    exact locate_full env fixed hx joined resolved noMismatch noLinked
  intro i lt j hj group supported s offer
  by_cases live : ∃ x, (law d.law q k).support x ∧ Active d plan en q a i (offset groups j) group s x
  · obtain ⟨x,hx,h⟩ := live
    exact (windows _ lt _ hj _ supported _ offer h.1 ⟨x,hx,h⟩
      (Nat.le_trans (schedule_width s offer) space)).bound pos game schedule finished record
  rw [(law d.law q k).probability_of_disjoint_support _ (fun x hx h => live ⟨x,hx,h⟩)]
  have nn := price_nonneg d errors pos
  exact Rat.add_nonneg nn nn

public theorem charge_full (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (fixed : FixedGroups d groups)
    (paid : Affordable q depth base) (easy : ¬ FullHard d plan en q a k depth base)
    (space : 1520 ≤ k) (windows : Windows env a e groups k)
    (move : ∀ P : Ω → Prop, (∀ v g, d.law.support v → Started d v g →
      FullLive d plan en q a (data d plan en q v g) → P v) →
        d.law.probability (Required d q a) ≤ d.law.probability P)
    (replayed : (law d.law q k).probability (Unmatched d plan en q a) ≤ 2 * e.hash) :
    d.law.probability (Required d q a) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) := by
  obtain ⟨f,δ,hf,pos,le,game,bad⟩ := Origins.ShareCases.product_bound env exchange
  have rest := full_windows_mass env errors pos game schedule finished record fixed space windows
  have moved := compare_full env gen paid easy move
  let nonfail := fun x => FullJoined d plan en q a x ∧ ¬ Mismatch d plan project tape x
  have part : (law d.law q k).probability nonfail ≤ 2 * e.hash + allowance d plan q e δ := by
    refine Origins.event_union _ ?_ replayed rest
    rintro x _ ⟨hit,no⟩
    by_cases h : Linked d plan en q a (Digest d q a) (project x) (tape x)
    · exact .inl ⟨hit.joined,no,h⟩
    exact .inr ⟨hit,no,h⟩
  have both := Origins.event_union _ (P := FullJoined d plan en q a)
    (fun x _ yes => by
      by_cases h : Mismatch d plan project tape x
      · exact .inr h
      exact .inl ⟨yes,h⟩) part (bad k)
  have total := Rat.le_trans moved (Rat.add_le_add_right.mpr both)
  rw [Rat.add_comm _ e.generator,← Rat.add_assoc,← Rat.add_assoc] at total
  exact Rat.le_trans total
    (Origins.ShareCases.charge (e := e) hf le plan.slots q.shares (attempts d.limits))

public theorem session_full (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (move : ∀ (a : d.Attacker) (P : Ω → Prop), (∀ v g, d.law.support v → Started d v g →
      FullLive d plan en q a (data d plan en q v g) → P v) →
        d.law.probability (Required d q a) ≤ d.law.probability P)
    (read : ∀ a, FullRead env a e) :
    d.game.SessionBound r (budget d v plan q e) := by
  rcases ServiceMass.session_or_excess env errors gen hash exchange schedule finished record v hr
    with settled | ⟨a,excess⟩
  · exact settled
  obtain ⟨last,_,fixed,k,space,windows,_,_,paid,test⟩ := read a
  have hashed := digests_parts env hash
    (final_parts env (session_questions env) (fun _ _ => witnessed_valid) last) k
  apply (Rat.not_le.mpr excess.underMeter _).elim
  refine charge_full env errors gen exchange schedule finished record fixed paid
    (fun hard => difficult_iff.mp hard test) space windows (move a) ?_
  exact Rat.le_trans (Origins.event_le _ fun _ _ h => h.2.2) hashed

end TlsAuthentication.Foundations.Generator.Machine
