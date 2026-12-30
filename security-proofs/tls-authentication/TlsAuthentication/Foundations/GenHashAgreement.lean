module

public import TlsAuthentication.Foundations.GenHashFixed
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.TranscriptObserved

/-! # Charging a copied ClientHello in both transcript comparisons

All packet costs are paid by the original games. The same attacker,
law and deployment are used for the generator decision, transcript
replay and every remaining session comparison.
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
open Origins (SignedOmission)
open Dictionary (Hit)
open Origins.TranscriptReplay (ObservedFields)
variable {z : Ω × Bytes} {part : Partition Ω} {side : Bool} {seed : Bytes}
  {seen : Bytes → Fields → Prop}

variable {k : Nat} {r : Recorder}
open Signatures.Order.BitsTest (Testable difficult_iff)
open ServiceMass (Required)

@[expose] public def OmissionRead (env : Conditional.Environment d plan en q) (a : d.Attacker) :=
  FinalOnly (omission_questions (a := a) env) ∧
    ∃ depth base, Affordable q depth base ∧ Testable depth base
      (fun r : Row d plan en q a (Hit d q a SignedOmission) => r.val.1)
        [⟨fun _ => True,fun r => r.val.2⟩]

@[expose] public def SessionRead (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (e : Advantages) :=
  (65536 < q.draws → Reproducible d en q a) ∧
  FinalOnly (session_questions (a := a) env) ∧
  ∃ groups, FixedGroups d groups ∧ ∃ k, 1520 ≤ k ∧ Windows env a e groups k ∧
    ∃ depth base, Affordable q depth base ∧ Testable depth base
      (fun r : LongRow d plan en q a k => r.val.1)
        [⟨fun _ => True,fun r => r.val.2⟩]

public theorem omission_read (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (read : ∀ a, OmissionRead env a) :
    Origins.OmissionEstimate d (Recorder.instrument Recorder.actual) q e := by
  intro a
  obtain ⟨last,_,_,paid,test⟩ := read a
  exact omission_parts (e := e) env gen hash paid (fun hard => difficult_iff.mp hard test)
    (final_parts env (omission_questions env)
      (fun _ _ => Origins.TranscriptReplay.valid env) last)

public theorem session_read (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (read : ∀ a, SessionRead env a e) :
    d.game.SessionBound r (budget d v plan q e) := by
  rcases ServiceMass.session_or_excess env errors gen hash exchange schedule finished record v hr
    with settled | ⟨a,excess⟩
  · exact settled
  obtain ⟨beyond,last,_,fixed,k,space,windows,_,_,paid,test⟩ := read a
  have ok : Reproducible d en q a := by
    rcases Nat.lt_or_ge 65536 q.draws with high | low
    · exact beyond high
    exact meter_reproducible env low
  have hashed := digests_parts env hash
    (final_parts env (session_questions env) (fun _ _ => witnessed_valid) last) k
  apply (Rat.not_le.mpr excess.underMeter _).elim
  refine charge_unmatched env errors gen exchange schedule finished record ok fixed paid
    (fun hard => difficult_iff.mp hard test) space windows ?_
  exact Rat.le_trans (Origins.event_le _ fun _ _ h => h.2.2) hashed

end TlsAuthentication.Foundations.Generator.Machine
