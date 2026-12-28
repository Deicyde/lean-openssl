module

public import TlsAuthentication.Foundations.CaExactRegisters
public import TlsAuthentication.Foundations.CaSynthesis
import all TlsAuthentication.Foundations.ReplayResidual

/-!
# A single authorization program and a single supported advice cell

An exception must simultaneously exceed the edge budget, evade every
family of short extractors on that same network program, and have an
advice cell of large public-input mass without a covering CA player.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Composition Experiment Spec.TlsConn
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}
  {a : d.Attacker} {z : Advice d} {i : Nat} {r : Recorder}

@[expose] public noncomputable def region (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) (ω : Ω) : Prop :=
  let input := authorityInput d.game en.book
  input ω ∈ ReplayTable.rowKeys d.law input (EdgeRow d plan en q a z i)

public structure Excess (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) (z : Advice d) (i : Nat) : Prop where
  positive : 0 < e.authority
  small : e.issuance < 1
  index : i < 16384
  edge : e.authority < d.law.probability (HasEdge d plan en q a i)
  mass : e.authority < d.law.probability (region d plan en q a z i)
  rows : e.authority < (edgeCount d plan en q a z i : Rat) * keyMassLimit
  noPlayer : ¬ CoversRows d plan en q a z i
  missed : ∀ (m : Nat) (trials : Nat → Advice d → Trial d.limits)
      (keys : Advice d → List Key) (n : Nat), (∀ w, (keys w).length ≤ n) →
      e.issuance < (m : Rat) * e.authority + (n : Rat) * keyMassLimit +
        d.law.probability (Miss d plan en q (instrument actual) a m trials keys)

public theorem Excess.cost (h : Excess d plan en q e a z i)
    (env : Conditional.Environment d plan en q) :
    q.work < sparseCost q (edgeCount d plan en q a z i) ∧
    ¬ Columns.Feasible d plan en q a z i ∧ ¬ Stream.Compiled d plan en q a z i := by
  have no : ¬ Stream.Compiled d plan en q a z i := fun c => h.noPlayer (c.covers env)
  exact ⟨Nat.lt_of_not_ge (fun ok => h.noPlayer (covers_sparse env a z i ok)),
    fun f => no (f.compiled env),no⟩

private theorem split (env : Conditional.Environment d plan en q)
    (high : e.authority < d.law.probability (HasEdge d plan en q a i)) :
    ∃ z, e.authority < d.law.probability (region d plan en q a z i) := by
  apply Classical.byContradiction
  intro none
  apply Rat.not_le.mpr high
  let input := authorityInput d.game en.book
  refine d.law.selection_bound_of_joint (advice d plan) en.seed _
    (region d plan en q a · i) _ ?_ (fun z => Rat.not_lt.mp (fun h => none ⟨z,h⟩)) ?_ ?_
  · intro ω hw hit
    exact (ReplayTable.mem_rowKeys _ _ _ _).mpr ⟨ω,hw,rfl,hit⟩
  · intro w seed
    rw [d.law.probability_congr (Q := fun ω => en.seed ω = seed ∧ advice d plan ω = w)
      (fun _ _ => and_comm), Rat.mul_comm]
    exact env.coins.seed_grid seed w
  · intro w u v hu hv eq
    simp only [region,env.registry.authorityInput_eq hu hv eq]

public theorem authorization_or_excess (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (errors : e.Nonnegative) (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) ∨ ∃ a z i, Excess d plan en q e a z i := by
  by_cases zero : e.authority = 0
  · exact .inl (authorization_zero env ca zero v r hr)
  by_cases large : 1 ≤ e.issuance
  · left
    intro a
    have h := Rat.add_le_add_left (c := e.issuance) |>.mpr
      (Conditional.worst_nonneg d (Meter.Overrun d q.draws))
    rw [Rat.add_zero] at h
    exact Rat.le_trans (d.law.probability_bounds _).2 (Rat.le_trans large h)
  by_cases ex : ∃ a z i, Excess d plan en q e a z i
  · exact .inr ex
  left
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.authorization_bound_independent full.all hr.all _).mp
  intro a
  apply Classical.byContradiction
  intro bad
  have edge : ∃ i, i < 16384 ∧ e.authority < d.law.probability (HasEdge d plan en q a i) := by
    apply Classical.byContradiction
    intro none
    have upper : d.law.probability (fun ω => ∃ j, j < 16384 ∧ HasEdge d plan en q a j ω) ≤
        e.issuance := d.law.union_bound 16384 _ e.authority
          (fun j hj => Rat.not_lt.mp (fun h => none ⟨j,hj,h⟩))
    apply bad
    refine Rat.le_trans (d.law.probability_le_add ?_)
      (Rat.le_trans (Rat.add_le_add_right.mpr upper)
        (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
    rintro ω hw within ⟨view,done,yes,_,last,t,b,w,cap,denied⟩
    obtain ⟨raw,⟨_,j,lt,eq⟩,forged⟩ := captured_forgery env.trust env.clock hw cap denied
    have size := Recorder.captured_cap (Recorder.actual_advances _ _) done cap
    exact ⟨j,Nat.lt_of_lt_of_le lt size,_,⟨rfl,within,view,done,yes,last,t,b,w,cap,rfl⟩,
      lt,eq.symm ▸ forged⟩
  obtain ⟨i,hi,edge⟩ := edge
  obtain ⟨z,mass⟩ := split (e := e) env edge
  apply ex
  refine ⟨a,z,i,Rat.lt_iff_le_and_ne.mpr ⟨errors.2.1,Ne.symm zero⟩,
    Rat.not_le.mp large,hi,edge,mass,?_,?_,?_⟩
  · apply Rat.not_le.mp
    intro low
    exact Rat.not_le.mpr mass (Rat.le_trans (inputs_mass env.registry env.enrollment _) low)
  · exact fun cover => Rat.not_le.mpr mass (covered_mass (e := e) env ca a z i cover)
  · intro m trials keys n len
    apply Rat.not_le.mp
    intro low
    exact bad (Rat.le_trans (denied_bound env ca _ a m trials keys n len)
      (Rat.add_le_add_right.mpr low))

end TlsAuthentication.Foundations.Authority.Exact
