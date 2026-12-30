module

public import TlsAuthentication.Foundations.GenMeterReduction
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-! # Separating transcript replay from the channel charge

Only transcripts of joined samples left after removing exchange
mismatches must be paid for. No cost bound on a table of full rows
is involved. The hash programs may compute their output bytes.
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
open Origins (SignedOmission)
open Dictionary (Hit)


@[expose] public def Unmatched (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) :=
  Joined d plan en q a x ∧ ¬ Mismatch d plan project tape x ∧
    Linked d plan en q a (Digest d q a) (project x) (tape x)

public theorem windows_mass (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (pos : 0 ≤ δ) (game : Channel.ExtractedKey (q.limits 0) f δ)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (ok : Reproducible d en q a) (fixed : FixedGroups d groups)
    (space : 1520 ≤ k) (windows : Windows env a e groups k) :
    (law d.law q k).probability (fun x => Joined d plan en q a x ∧ FinalCases d plan en q a x) ≤
      allowance d plan q e δ := by
  refine six_cases (ε := perCase d e δ) plan.slots (q.shares+1)
    (fun i j => Active d plan en q a i (offset groups j))
    (fun _ hx hit => locate env ok fixed hx hit.1 hit.2) ?_
  intro i lt j hj group supported s offer
  by_cases live : ∃ x, (law d.law q k).support x ∧ Active d plan en q a i (offset groups j) group s x
  · obtain ⟨x,hx,h⟩ := live
    exact (windows _ lt _ hj _ supported _ offer h.1 ⟨x,hx,h⟩
      (Nat.le_trans (schedule_width s offer) space)).bound pos game schedule finished record
  rw [(law d.law q k).probability_of_disjoint_support _ (fun x hx h => live ⟨x,hx,h⟩)]
  have nn := price_nonneg d errors pos
  exact Rat.add_nonneg nn nn

public theorem charge_unmatched (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (ok : Reproducible d en q a) (fixed : FixedGroups d groups)
    (paid : Affordable q depth base) (easy : ¬ LongHard d plan en q a k depth base)
    (space : 1520 ≤ k) (windows : Windows env a e groups k)
    (replayed : (law d.law q k).probability (Unmatched d plan en q a) ≤ 2 * e.hash) :
    d.law.probability (Required d q a) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) := by
  obtain ⟨f,δ,hf,pos,le,game,bad⟩ := Origins.ShareCases.product_bound env exchange
  have rest := windows_mass env errors pos game schedule finished record ok fixed space windows
  have moved := compare_both env gen paid easy
  let nonfail := fun x => Joined d plan en q a x ∧ ¬ Mismatch d plan project tape x
  have part : (law d.law q k).probability nonfail ≤ 2 * e.hash + allowance d plan q e δ := by
    refine Origins.event_union _ ?_ replayed rest
    rintro x hx ⟨hit,no⟩
    by_cases h : Linked d plan en q a (Digest d q a) (project x) (tape x)
    · exact .inl ⟨hit,no,h⟩
    exact .inr ⟨hit,((classify_both env hx hit).resolve_left no).resolve_left h,no,h⟩
  have both := Origins.event_union _ (P := Joined d plan en q a)
    (fun x _ yes => by
      by_cases h : Mismatch d plan project tape x
      · exact .inr h
      exact .inl ⟨yes,h⟩) part (bad k)
  have total := Rat.le_trans moved (Rat.add_le_add_right.mpr both)
  rw [Rat.add_comm _ e.generator,← Rat.add_assoc,← Rat.add_assoc] at total
  exact Rat.le_trans total
    (Origins.ShareCases.charge (e := e) hf le plan.slots q.shares (attempts d.limits))

end TlsAuthentication.Foundations.Generator.Machine
