module

public import TlsAuthentication.Foundations.Challenge
import all TlsAuthentication.Foundations.SessionUnion
import all tls.KeySchedule

/-!
# One terminal channel test

The privacy experiment compares the two record choices for the same
player. The ideal branch can then be covered by either a fresh authenticated
record or a fresh Finished tag. The two record charges share one budget.
-/

namespace TlsAuthentication.Foundations.Origins
open Composition

/-- One fixed suite, with each player independent of its own challenge tape. -/
public structure Terminal {Ω : Type} (law : Law Ω) (q : Resources) where
  suite : Spec.Tls13.Suite
  offered : Channel.Offered suite
  privacy : Oracle.Challenge law q.records (suite.keyLen + suite.ivLen)
  integrity : Oracle.Challenge law q.records (suite.keyLen + suite.ivLen)
  finish : Oracle.Challenge law (q.limits 1) suite.hash.L

namespace Terminal
variable {Ω : Type} {law : Law Ω} {q : Resources}

/-- Pointwise simulation requirements on supported samples. In particular
the second inclusion applies to every positive ideal test, even if the
original event does not occur on that sample. -/
@[expose] public def Covers (t : Terminal law q) (P : Ω → Prop) : Prop :=
  (∀ ω, law.support ω → P ω →
    t.privacy.event (fun p => Channel.recordGuess t.suite p false) ω) ∧
  (∀ ω, law.support ω → t.privacy.event (fun p => Channel.recordGuess t.suite p true) ω →
    t.integrity.event (Channel.recordForgery t.suite) ω ∨
    t.finish.event (Channel.tagForgery t.suite) ω)

/-- Charge privacy once, then integrity and Finished once each. No
independence across the three events is used for the union bound. -/
public theorem bound {e : Advantages} {P : Ω → Prop}
    (t : Terminal law q) (covers : t.Covers P)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    law.probability P ≤ e.finished + e.record := by
  obtain ⟨privacy, integrity, _, _, budget, secure⟩ := record
  have difference := t.privacy.gap (ε := privacy)
    (fun p => Channel.recordGuess t.suite p false)
    (fun p => Channel.recordGuess t.suite p true) (fun p ok =>
      (secure t.suite t.offered law _ t.privacy.uniform p ok).1)
  have records := t.integrity.bound (ε := integrity) (Channel.recordForgery t.suite)
    (fun p ok => (secure t.suite t.offered law _ t.integrity.uniform p ok).2)
  have tags := t.finish.bound (ε := e.finished) (Channel.tagForgery t.suite)
    (finished.2 t.suite t.offered law _ t.finish.uniform)
  have ideal := event_union law covers.2 records tags
  have real := Rat.le_trans (event_le law covers.1) difference.1
  have total := Rat.le_trans real (Rat.add_le_add_right.mpr ideal)
  rw [Rat.add_comm integrity e.finished, Rat.add_assoc, Rat.add_comm integrity privacy] at total
  exact Rat.le_trans total (Rat.add_le_add_left.mpr budget)

end Terminal
end TlsAuthentication.Foundations.Origins
