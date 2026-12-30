module

public import TlsAuthentication.Foundations.SessionSealSchedule
public import TlsAuthentication.Foundations.ShareExactSchedule
public import TlsAuthentication.Foundations.ShareCasesSwitch
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-!
# Price of a successful exchange followed by expansion and record tests

The simulation carries one exchange player, one expansion player and a
family of register selectors. There are no abstract terminal experiments.
The two remaining comparisons are on the same draw. The first checks
that the expansion test fires and the second checks the ideal record.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Spec.Tls13 Spec.TlsConn Spec.Tlsext Oracle Channel SessionProduct

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {n : Nat} {e : Advantages} {f g : Rat}

public structure Route (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources) (n : Nat) where
  slot : Nat
  off : Nat
  group : NamedGroup
  suite : Suite
  active : slot < plan.slots
  space : off + clientWidth group ≤ q.draws
  supported : group ∈ supportedGroups
  offer : Offered suite
  reserve : scheduleWidth suite ≤ n
  choose : ShareExact.Advice d → EligiblePlayer (q.limits 0)
  expand : Compiler Ω (q.limits 16)
  flights : Family Ω q

namespace Route
variable (r : Route d plan q n)

@[expose] public def success (en : Enrollment Ω) (ideal : Bool) :=
  ShareExact.Success plan en r.slot r.off r.suite r.group r.choose ideal

@[expose] public def expanded (ideal : Bool) :=
  (scheduleChallenge d.law q n r.suite r.reserve r.expand).event
    (fun p => expandGuess r.suite p ideal)

@[expose] public def missedKey (en : Enrollment Ω) (x : Draw Ω) :=
  r.success en true x ∧ ¬ r.expanded false x

@[expose] public def missedRecord (x : Draw Ω) :=
  r.expanded true x ∧ ¬ r.flights.table r.suite x

public theorem cost (env : Conditional.Environment d plan en q)
    (game : ExtractedKey (q.limits 0) f g)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (record : RecordSecurity q.records e.record) :
    let w := law d.law q n
    w.probability (r.success en false) ≤
      g + e.schedule + (1520 * e.record + w.probability r.missedRecord + w.probability (r.missedKey en)) := by
  have first := ShareExact.success_gap env.coins (Nat.le_trans (by decide) env.cost.draws)
    r.active r.space (ShareExact.digest_room r.reserve) r.choose r.offer r.supported game
  have last := r.flights.schedule env.cost r.offer record schedule r.reserve r.expand
  let w := law d.law q n
  have mid : w.probability (r.success en true) ≤
      w.probability (r.expanded false) + w.probability (r.missedKey en) :=
    w.probability_le_add (fun _ _ no yes => Classical.byContradiction (fun miss => no ⟨yes,miss⟩))
  have pay := Rat.le_trans first.1 (Rat.add_le_add_right.mpr
    (Rat.le_trans mid (Rat.add_le_add_right.mpr last)))
  rw [Rat.add_comm _ g, Rat.add_comm _ e.schedule, Rat.add_assoc e.schedule,
    ← Rat.add_assoc g] at pay
  exact pay

end Route
end TlsAuthentication.Foundations.Origins.SessionCut.Batch
