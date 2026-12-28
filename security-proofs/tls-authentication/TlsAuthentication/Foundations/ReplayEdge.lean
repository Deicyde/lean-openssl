module

public import TlsAuthentication.Foundations.ReplayBody

/-!
# Only the rows used by the authorization reduction need be represented

Fix an independent tape and a byte offset. The replay need only agree
where the original flight supplies an unissued edge at this offset.
The choice of the circuit precedes the sampled enrollment. All of its
parameters, including constants, are charged in the original game.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

@[expose] public def EdgeRow (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d)
    (i : Nat) (ω : Ω) (body : Bytes) : Prop :=
  Delivered d plan q a z ω body ∧ i < body.length ∧ (en.book ω).Forgery (candidateAt body i)

@[expose] public def HasEdge (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (i : Nat) (ω : Ω) : Prop :=
  ∃ body, EdgeRow d plan en q a (advice d plan ω) i ω body

public theorem authorization_of_edges (env : Conditional.Environment d plan en q)
    (each : ∀ a i, i < 16384 → d.law.probability (HasEdge d plan en q a i) ≤ e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.authorization_bound_independent full.all hr.all _).mp
  intro attack
  have upper : d.law.probability (fun ω => ∃ i, i < 16384 ∧ HasEdge d plan en q attack i ω)
      ≤ e.issuance :=
    d.law.union_bound 16384 _ e.authority (each attack)
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr upper)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) attack)))
  rintro ω hw within ⟨view, done, yes, _, last, t, b, w, cap, denied⟩
  obtain ⟨raw, ⟨_, i, lt, eq⟩, forged⟩ := captured_forgery env.trust env.clock hw cap denied
  have size := Recorder.captured_cap (Recorder.actual_advances _ _) done cap
  exact ⟨i, Nat.lt_of_lt_of_le lt size, _, ⟨rfl, within, view, done, yes, last, t, b, w,
    cap, rfl⟩, lt, eq.symm ▸ forged⟩

/-- The simulator is needed on a partial relation chosen for each offset.
No output specification is imposed at any other enrollment. -/
public theorem authorization_of_edge_replay (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (build : ∀ a z i, i < 16384 → ∃ replay : Extract.Replay, replay.size + 54 ≤ q.work ∧
      ∀ ω, d.law.support ω → ∀ x, EdgeRow d plan en q a z i ω x →
        x <+: replay.bytes (authorityInput d.game en.book ω))
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  refine authorization_of_edges env ?_ v r hr
  intro a i hi
  let chosen := fun z => Classical.choose (build a z i hi)
  have good := fun z => Classical.choose_spec (build a z i hi)
  refine sampled_bound (q := q) (e := e) env.registry env.coins ca
    (fun z => (chosen z).player i) (fun z => (chosen z).eligible_of_size i (good z).1) _ ?_
  rintro ω hw ⟨x,hx⟩
  have nonempty := hx.2.2.nonempty
  rw [(chosen _).correct_of_nonempty i _ ((good _).2 ω hw x hx) nonempty]
  exact hx.2.2

public theorem authorization_of_edge_cost (env : Conditional.Environment d plan en q)
    (work : ∀ a z i, i < 16384 → tableCost d en q (EdgeRow d plan en q a z i) ≤ q.work)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  refine authorization_of_edge_replay env ca ?_ v r hr
  intro a z i hi
  obtain ⟨replay,price,ok⟩ := synthesize env a z (EdgeRow d plan en q a z i) (fun _ _ h => h.1)
  exact ⟨replay,Nat.le_trans price (work a z i hi),ok⟩

end TlsAuthentication.Foundations.Authority
