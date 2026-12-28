module

public import TlsAuthentication.Foundations.ReplayPrice
public import TlsAuthentication.Foundations.ReplayLiteral

/-!
# What is left of the authority simulation

The player may be chosen separately for each offset and independent tape.
Two tests can remove a cell entirely. Count its distinct enrollment inputs
and charge their mass, or compile a sparse table at the actual work limit.
A remaining player has to preserve the CA candidate event only on the
selected rows. It has no obligation on successful honest connections.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

/-- A pointwise simulation. It need not recognize the event and need
not output the original certificate if another candidate suffices. -/
@[expose] public def CoversRows (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) : Prop :=
  ∃ p, Oracle.Eligible (q.limits 0) p ∧ ∀ ω, d.law.support ω →
    ∀ x, EdgeRow d plan en q a z i ω x →
    (en.book ω).Forgery
      (Oracle.run p (authorityInput d.game en.book ω) (fun _ _ => ((), [])) ()).2.left

public theorem covers_of_prefix (a : d.Attacker) (z : Advice d) (i : Nat)
    (replay : Extract.Replay) (price : replay.size + 54 ≤ q.work)
    (works : ∀ ω, d.law.support ω → ∀ x, EdgeRow d plan en q a z i ω x →
      x <+: replay.bytes (authorityInput d.game en.book ω)) :
    CoversRows d plan en q a z i := by
  refine ⟨replay.player i, replay.eligible_of_size i price, ?_⟩
  intro ω hw x hx
  rw [replay.correct_of_nonempty i _ (works _ hw x hx) hx.2.2.nonempty]
  exact hx.2.2

public theorem covers_sparse (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d) (i : Nat)
    (work : sparseCost q (edgeCount d plan en q a z i) ≤ q.work) :
    CoversRows d plan en q a z i := by
  obtain ⟨r,price,ok⟩ := sparse_synthesize env a z (EdgeRow d plan en q a z i) (fun _ _ h => h.1)
  exact covers_of_prefix a z i r (Nat.le_trans price work) ok

@[expose] public def Residual (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (ε : Rat) : Prop :=
  0 < ε → 16384 * ε < 1 → ∀ a z i, i < 16384 →
    q.work < sparseCost q (edgeCount d plan en q a z i) →
    ε < (edgeCount d plan en q a z i : Rat) * keyMassLimit →
    CoversRows d plan en q a z i

public theorem residual_of_body (body : BodyReplay d plan en q) (ε : Rat) :
    Residual d plan en q ε := by
  intro _ _ a z i _ _ _
  obtain ⟨r,price,ok⟩ := body a z
  refine covers_of_prefix a z i r price ?_
  rintro ω hw _ ⟨⟨fixed,within,x,done,yes,last,t,b,w,cap,rfl⟩,_⟩
  exact ok ω hw fixed within x done yes last t b w cap

/-- For a fixed edge row, the input determines the *entire* CA book
on support. Thus the same oracle output has the same game predicate on
all copies of that encoding, even on tapes with other host answers. -/
private theorem covered_mass (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (z : Advice d) (i : Nat) (covered : CoversRows d plan en q a z i) :
    d.law.probability (fun ω => authorityInput d.game en.book ω ∈
      ReplayTable.rowKeys d.law (authorityInput d.game en.book) (EdgeRow d plan en q a z i))
        ≤ e.authority := by
  obtain ⟨p,ok,works⟩ := covered
  refine Rat.le_trans ?_ (ca p ok)
  have sub := d.law.probability_le_add
    (P := fun ω => authorityInput d.game en.book ω ∈
      ReplayTable.rowKeys d.law (authorityInput d.game en.book) (EdgeRow d plan en q a z i))
    (Q := fun ω => (en.book ω).Forgery
      (Oracle.run p (authorityInput d.game en.book ω) (fun _ _ => ((), [])) ()).2.left)
    (Bad := fun _ => False) (by
      intro u hu _ hit
      obtain ⟨v,hv,eq,x,hx⟩ := (ReplayTable.mem_rowKeys _ _ _ _).mp hit
      have same := env.registry.replay_book env.enrollment hv hu
        (fun j => congrArg (fun bs => Circuit.wire bs j) eq)
      have pay := works v hv x hx
      rw [same,eq] at pay
      exact pay)
  rw [d.law.probability_false, Rat.add_zero] at sub
  exact sub

/-- Applies to the original calibration, exact primitive bound, and any
complete recorder. The residual hypothesis is required only in the
positive, nontrivial regime and only after both automatic tests fail. -/
public theorem authorization_of_residual (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (errors : e.Nonnegative) (remaining : Residual d plan en q e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  by_cases zero : e.authority = 0
  · exact authorization_zero env ca zero v r hr
  have pos : 0 < e.authority := Rat.lt_iff_le_and_ne.mpr ⟨errors.2.1,Ne.symm zero⟩
  by_cases large : 1 ≤ e.issuance
  · intro a
    refine Rat.le_trans (d.law.probability_bounds _).2 (Rat.le_trans large ?_)
    have meter := Conditional.worst_nonneg d (Meter.Overrun d q.draws)
    have add := (Rat.add_le_add_left (c := e.issuance)).mpr meter
    rw [Rat.add_zero] at add
    exact add
  have small : e.issuance < 1 := Rat.not_le.mp large
  refine authorization_of_edges env ?_ v r hr
  intro a i hi
  let input := authorityInput d.game en.book
  let keys := fun z => ReplayTable.rowKeys d.law input (EdgeRow d plan en q a z i)
  refine d.law.selection_bound_of_joint (advice d plan) en.seed _
    (fun z ω => input ω ∈ keys z) _ ?_ ?_ ?_ ?_
  · intro ω hw hit
    exact (ReplayTable.mem_rowKeys _ _ _ _).mpr ⟨ω,hw,rfl,hit⟩
  · intro z
    by_cases mass : (edgeCount d plan en q a z i : Rat) * keyMassLimit ≤ e.authority
    · exact Rat.le_trans (inputs_mass env.registry env.enrollment (keys z)) mass
    refine covered_mass (e := e) env ca a z i ?_
    by_cases fit : sparseCost q (edgeCount d plan en q a z i) ≤ q.work
    · exact covers_sparse env a z i fit
    exact remaining pos small a z i hi (Nat.lt_of_not_ge fit) (Rat.not_le.mp mass)
  · intro z seed
    rw [d.law.probability_congr (Q := fun ω => en.seed ω = seed ∧ advice d plan ω = z)
      (fun _ _ => and_comm), Rat.mul_comm]
    exact env.coins.seed_grid seed z
  · intro z u w hu hw eq
    unfold input
    rw [env.registry.authorityInput_eq hu hw eq]

end TlsAuthentication.Foundations.Authority
