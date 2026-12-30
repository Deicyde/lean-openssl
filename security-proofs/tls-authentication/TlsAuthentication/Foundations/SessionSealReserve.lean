module

public import TlsAuthentication.Foundations.SessionSealActual
public import TlsAuthentication.Foundations.SessionProductExpand
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-!
# Simultaneous integrity tests on the adaptive schedule reserve

At each possible byte position a flight and its selector are functions
of all the other randomness. This includes the independent Finished key.
The union is taken before consulting the adaptive expansion table.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Spec.Tls13 Oracle Channel SessionProduct

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {s : Suite} {n : Nat} {ε : Rat}

public structure Family (Ω : Type) (q : Resources) where
  parts : Nat → Outside Ω → List Bytes
  limit : ∀ i a, (parts i a).length ≤ maxSeals
  test : Nat → Outside Ω → Selector q

@[expose] public def Family.atKey (f : Family Ω q) (s : Suite) (i : Nat)
    (x : Draw Ω) (key : Bytes) :=
  let aux := outside i (keyWidth s) x
  Selected s (f.parts i aux) (f.test i aux) key

@[expose] public def Family.atOffset (f : Family Ω q) (s : Suite) (i : Nat) (x : Draw Ω) :=
  i + blockWidth s ≤ scheduleWidth s ∧ f.atKey s i x (slice i (keyWidth s) x)

private theorem nonnegative (record : RecordSecurity q.records ε) : 0 ≤ ε := by
  obtain ⟨_,_,a,b,le,_⟩ := record
  exact Rat.le_trans (Rat.add_nonneg a b) le

public theorem Family.position (f : Family Ω q) (cost : Adequate d plan en q)
    (offer : Offered s) (record : RecordSecurity q.records ε)
    (fit : scheduleWidth s ≤ n) (i : Nat) :
    (law d.law q n).probability (f.atOffset s i) ≤ ε := by
  by_cases enough : i + blockWidth s ≤ scheduleWidth s
  · have room : i + keyWidth s ≤ n := by unfold blockWidth at enough; omega
    have split := (reserve_split d.law q n).interval i (keyWidth s) room
    refine Rat.le_trans ?_ (independent cost offer record split.uniform (outside i (keyWidth s))
      split.joint (f.parts i) (f.limit i) (f.test i))
    apply Origins.event_le
    exact fun _ _ h => h.2
  · have empty : f.atOffset s i = fun _ => False :=
      funext fun _ => propext ⟨fun h => enough h.1,False.elim⟩
    rw [empty,Law.probability_false]
    exact nonnegative record

@[expose] public def Family.any (f : Family Ω q) (s : Suite) (x : Draw Ω) :=
  ∃ i, i < 1520 ∧ f.atOffset s i x

public theorem Family.bound (f : Family Ω q) (cost : Adequate d plan en q)
    (offer : Offered s) (record : RecordSecurity q.records ε)
    (fit : scheduleWidth s ≤ n) :
    (law d.law q n).probability (f.any s) ≤ 1520 * ε := by
  have all := (law d.law q n).union_bound 1520 (f.atOffset s) ε
    (fun i _ => f.position cost offer record fit i)
  exact all

public theorem Family.price (f : Family Ω q) (cost : Adequate d plan en q)
    (offer : Offered s) (record : RecordSecurity q.records ε)
    (fit : scheduleWidth s ≤ n) :
    (law d.law q n).probability (f.any s) ≤ (attempts d.limits : Rat) * ε := by
  have enough : 1520 ≤ attempts d.limits := by
    have := cost.traffic
    unfold attempts
    omega
  exact Rat.le_trans (f.bound cost offer record fit)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr enough) (nonnegative record))

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
