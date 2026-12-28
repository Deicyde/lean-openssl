module

public import TlsAuthentication.Foundations.DigestPartition
import all TlsAuthentication.Foundations.SessionUnion

/-!
# A detector can use the two games without a global enumeration

On an ideal positive, either name a nonce on one affordable slice or
produce the three fields of a recorded transcript with three rewired
network rounds. The two hash players can take different routes. The
choice of route on each side precedes the fresh challenge.
-/

namespace TlsAuthentication.Foundations.Origins.DigestJoint
open Targets Composition Circuit Experiment Generator TranscriptReplay Spec.TlsConn
open Dictionary (nonce Hit Occurs)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {u : Ω} {P : Ω → Prop} {e : Advantages}

public inductive Route (Ω : Type) (l : Limits) where
  | rows (s : Selection Ω)
  | rounds (pick : Ω × Bytes → HashWire.Trial l)

@[expose] public def Replayed (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (r : Route Ω d.limits) (x : Trial Ω) : Prop :=
  match r with
  | .rows s => Paid d plan q a s x
  | .rounds pick =>
    let t := pick (x.1,x.2.2)
    Entries d plan q a x.2.1
      ⟨t.first.payload x.2.1,t.client.payload x.2.1,t.server.payload x.2.1⟩

public theorem replayed_bound (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (a : d.Attacker) (r : Route Ω d.limits) :
    (joint d q).probability (Replayed d plan q a r) ≤ e.hash := by
  cases r with
  | rows s => exact paid_bound env hash a s
  | rounds pick =>
    refine Rat.le_trans (Origins.event_le _ (Q := Readout.RepresentsAt pick) ?_)
      (Readout.price (e := e) env hash pick)
    exact fun x _ h => valid_entry env (a := a) h

@[expose] public def Recognized (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) :=
  ∃ t : Readout.TestRound d.limits, ∃ left right : Route Ω d.limits,
    (∀ u, d.law.support u → P u → t.bit (Probe.aux d plan en u) (nonce d a u)) ∧
    ∀ x, (joint d q).support x → Readout.Ideal d plan en t x →
      Replayed d plan q a left x ∨ Replayed d plan q a right x

public theorem recognized_bound (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (sub : ∀ u, d.law.support u → P u → Event d plan q a u)
    (test : Recognized d plan en q a P) :
    d.law.probability P ≤ e.generator + 2 * e.hash := by
  obtain ⟨t,left,right,real,ideal⟩ := test
  have cap : d.law.probability P ≤ d.law.probability (Readout.Real d plan en a t) := by
    apply Origins.event_le
    intro u hu h
    obtain ⟨⟨v,last,trace,b,w,done,obs,eq⟩,_⟩ := occurrence env hu (sub u hu h)
    exact ⟨v,last,trace,b,w,done,obs,by rw [eq]; exact real u hu h⟩
  have both := Origins.event_union _ ideal (replayed_bound (e := e) env hash a left)
    (replayed_bound (e := e) env hash a right)
  rw [show (2:Rat) = 1+1 by decide +kernel,Rat.add_mul,Rat.one_mul,Rat.add_comm e.generator]
  exact Rat.le_trans cap (Rat.le_trans (Readout.transfer (e := e) env gen a t)
    (Rat.add_le_add_right.mpr both))

end TlsAuthentication.Foundations.Origins.DigestJoint
