module

public import TlsAuthentication.Foundations.ReplayResidual

/-!
# Pooling the authority budget across selected inputs

An event can be split into overlapping subsets after fixing the independent
advice. The subsets need not correspond to certificate offsets. Each uses
one of the existing 16384 charges, via either the enrollment dictionary or
a single eligible player. The player must work on all supported members
of the subset simultaneously. Arbitrary extra successes are harmless.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

/-- The distinct encodings of supported members of a subset. -/
@[expose] public noncomputable def batchKeys (law : Law Ω) (view : Ω → Circuit.Bits)
    (B : Ω → Prop) : List Circuit.Bits := ReplayTable.rowKeys law view (fun ω _ => B ω)

public theorem mem_batchKeys {law : Law Ω} {view : Ω → Circuit.Bits}
    {B : Ω → Prop} {x : Circuit.Bits} :
    x ∈ batchKeys law view B ↔ ∃ ω, law.support ω ∧ view ω = x ∧ B ω := by
  rw [batchKeys, ReplayTable.mem_rowKeys]
  exact ⟨fun ⟨ω,hw,eq,_,hit⟩ => ⟨ω,hw,eq,hit⟩, fun ⟨ω,hw,eq,hit⟩ => ⟨ω,hw,eq,[],hit⟩⟩

/-- Either accounting method consumes at most one primitive charge. -/
@[expose] public def Funded (d : Deployment Ω S) (en : Enrollment Ω) (q : Resources)
    (ε : Rat) (B : Ω → Prop) : Prop :=
  ((batchKeys d.law (authorityInput d.game en.book) B).length : Rat) * keyMassLimit ≤ ε ∨
    ∃ p, Oracle.Eligible (q.limits 0) p ∧ ∀ ω, d.law.support ω → B ω →
      (en.book ω).Forgery
        (Oracle.run p (authorityInput d.game en.book ω) (fun _ _ => ((), [])) ()).2.left

/-- Charge the entire enrollment class, including atoms with other advice. -/
public theorem Funded.mass (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    {B : Ω → Prop} (paid : Funded d en q e.authority B) :
    d.law.probability (fun ω => authorityInput d.game en.book ω ∈
      batchKeys d.law (authorityInput d.game en.book) B) ≤ e.authority := by
  rcases paid with small | ⟨p,ok,works⟩
  · exact Rat.le_trans (inputs_mass env.registry env.enrollment _) small
  refine Rat.le_trans ?_ (ca p ok)
  have sub := d.law.probability_le_add
    (P := fun ω => authorityInput d.game en.book ω ∈ batchKeys d.law (authorityInput d.game en.book) B)
    (Q := fun ω => (en.book ω).Forgery
      (Oracle.run p (authorityInput d.game en.book ω) (fun _ _ => ((), [])) ()).2.left)
    (Bad := fun _ => False) (by
      intro u hu _ hit
      obtain ⟨v,hv,eq,yes⟩ := mem_batchKeys.mp hit
      have same := env.registry.replay_book env.enrollment hv hu
        (fun j => congrArg (fun bs => Circuit.wire bs j) eq)
      have pay := works v hv yes
      rw [same,eq] at pay
      exact pay)
  rwa [d.law.probability_false, Rat.add_zero] at sub

/-- The index of the paid subset can depend on the entire successful
sample. No such dependence is allowed when choosing the player for a subset. -/
public theorem authorization_of_partial_subsets (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (paid : ∀ a : d.Attacker, ∀ z : Advice d, ∃ (n : Nat) (B : Nat → Ω → Prop) (other : List Circuit.Bits),
      (∀ j, j < n → Funded d en q e.authority (B j)) ∧
      (n : Rat) * e.authority + (other.length : Rat) * keyMassLimit ≤ e.issuance ∧
      ∀ ω, d.law.support ω → ∀ i body, EdgeRow d plan en q a z i ω body →
        (∃ j, j < n ∧ B j ω) ∨ authorityInput d.game en.book ω ∈ other)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.authorization_bound_independent full.all hr.all _).mp
  intro a
  let n := fun z => Classical.choose (paid a z)
  have specs := fun z => Classical.choose_spec (paid a z)
  let B := fun z => Classical.choose (specs z)
  have parts := fun z => Classical.choose_spec (specs z)
  let other := fun z => Classical.choose (parts z)
  have good := fun z => Classical.choose_spec (parts z)
  let input := authorityInput d.game en.book
  let keys := fun z j => batchKeys d.law input (B z j)
  have upper : d.law.probability (fun ω => ∃ i, HasEdge d plan en q a i ω) ≤ e.issuance := by
    refine d.law.selection_bound_of_joint (advice d plan) en.seed _
      (fun z ω => (∃ j, j < n z ∧ input ω ∈ keys z j) ∨ input ω ∈ other z) _ ?_ ?_ ?_ ?_
    · rintro ω hw ⟨i,body,edge⟩
      rcases (good _).2.2 ω hw i body edge with ⟨j,hj,hit⟩ | mem
      · exact Or.inl ⟨j,hj,mem_batchKeys.mpr ⟨ω,hw,rfl,hit⟩⟩
      · exact Or.inr mem
    · intro z
      have selected := d.law.union_bound (n z) (fun j ω => input ω ∈ keys z j) e.authority
        (fun j hj => Funded.mass (e := e) env ca ((good z).1 j hj))
      have tail := inputs_mass env.registry env.enrollment (other z)
      refine Rat.le_trans (d.law.probability_le_add ?_)
        (Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.mpr selected)
          (Rat.add_le_add_left.mpr tail)) (good z).2.1)
      exact fun _ _ no hit => hit.resolve_right no
    · intro z seed
      rw [d.law.probability_congr (Q := fun ω => en.seed ω = seed ∧ advice d plan ω = z)
        (fun _ _ => and_comm), Rat.mul_comm]
      exact env.coins.seed_grid seed z
    · intro z u w hu hw eq
      unfold input
      rw [env.registry.authorityInput_eq hu hw eq]
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr upper)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  rintro ω hw within ⟨view,done,yes,_,last,t,b,w,cap,denied⟩
  obtain ⟨_,⟨_,i,lt,eq⟩,forged⟩ := captured_forgery env.trust env.clock hw cap denied
  exact ⟨i,_,⟨rfl,within,view,done,yes,last,t,b,w,cap,rfl⟩,lt,eq.symm ▸ forged⟩

/-- Using the full set of charges leaves no enrollment tail to pay for. -/
public theorem authorization_of_subsets (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (paid : ∀ a : d.Attacker, ∀ z : Advice d, ∃ B : Nat → Ω → Prop,
      (∀ j, j < 16384 → Funded d en q e.authority (B j)) ∧
      ∀ ω, d.law.support ω → ∀ i body, EdgeRow d plan en q a z i ω body →
        ∃ j, j < 16384 ∧ B j ω)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  refine authorization_of_partial_subsets env ca ?_ v r hr
  intro a z
  obtain ⟨B,ok,hit⟩ := paid a z
  refine ⟨16384,B,[],ok,?_,fun ω hw i body h => Or.inl (hit ω hw i body h)⟩
  rw [List.length_nil,show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul,Rat.add_zero]
  exact Rat.le_refl

/-- Select any public input coordinates and keep their order. -/
@[expose] public def batchView (d : Deployment Ω S) (en : Enrollment Ω)
    (indices : List Nat) (ω : Ω) : Circuit.Bits :=
  indices.map (Circuit.wire (authorityInput d.game en.book ω))

private theorem view_eq {a b : Circuit.Bits} {n : Nat} (ha : a.length = n) (hb : b.length = n)
    (h : ∀ i, i < n → Circuit.wire a i = Circuit.wire b i) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hi hj
  simpa only [Circuit.wire, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] using h i (Nat.lt_of_lt_of_eq hi ha)

/-- One short answer per active projected class. Different classes may
use different answers. Each class may include arbitrarily many keys. -/
public theorem Funded.projected {B : Ω → Prop} {ε : Rat}
    (indices : List Nat) (width n : Nat) (answer : Circuit.Bits → Bytes)
    (bounded : ∀ i ∈ indices, i < width)
    (price : Lookup.projectBudget width indices.length n
      (batchKeys d.law (batchView d en indices) B).length + 54 ≤ q.work)
    (works : ∀ ω, d.law.support ω → B ω →
      (answer (batchView d en indices ω)).length ≤ n ∧
      (en.book ω).Forgery (candidateAt (answer (batchView d en indices ω)) 0)) :
    Funded d en q ε B := by
  let keys := batchKeys d.law (batchView d en indices) B
  let table : List Lookup.Row := keys.map (fun k => (k,answer k))
  let r := Lookup.project indices n table
  have cost : r.size + 54 ≤ q.work := by
    have pay := Lookup.project_size_le width indices n table bounded
    rw [show table.length = keys.length from List.length_map _] at pay
    exact Nat.le_trans (Nat.add_le_add_right pay _) price
  have valid : ∀ p ∈ table, p.1.length = indices.length ∧ p.2.length ≤ n ∧ p.2 = answer p.1 := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ω,hw,rfl,hit⟩ := mem_batchKeys.mp hk
    exact ⟨List.length_map _,(works ω hw hit).1,rfl⟩
  have sep : ∀ p ∈ table, ∀ s ∈ table, p.2 ≠ s.2 →
      ∃ i, i < indices.length ∧ Circuit.wire p.1 i ≠ Circuit.wire s.1 i := by
    intro p hp s hs ne
    apply Classical.byContradiction
    intro no
    have same := view_eq (valid p hp).1 (valid s hs).1 (by
      intro i hi
      exact Classical.byContradiction (fun diff => no ⟨i,hi,diff⟩))
    exact ne ((valid p hp).2.2.trans ((congrArg answer same).trans (valid s hs).2.2.symm))
  refine Or.inr ⟨r.player 0,r.eligible_of_size 0 cost,?_⟩
  intro ω hw hit
  have incl : answer (batchView d en indices ω) <+: r.bytes (authorityInput d.game en.book ω) := by
    unfold r
    rw [Lookup.project_bytes]
    exact Lookup.correct indices.length n table (fun _ hp => (valid _ hp).2.1) sep
      (batchView d en indices ω,answer (batchView d en indices ω))
      (List.mem_map.mpr ⟨_,mem_batchKeys.mpr ⟨ω,hw,rfl,hit⟩,rfl⟩)
  have yes := (works ω hw hit).2
  rw [r.correct_of_nonempty 0 _ incl yes.nonempty]
  exact yes

end TlsAuthentication.Foundations.Authority
