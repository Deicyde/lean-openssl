module

public import TlsAuthentication.Foundations.CaExecSelect
import all TlsAuthentication.Foundations.Randomness

/-! # The unrestricted authorization estimate and the executable path picker

The original 16,384 charges can be assigned to arbitrary overlapping
subsets. There is no cost for deciding membership because *all* players
are run in the union bound. Each one's circuit must be fixed on its own
subset. A failure requires a subset that defeats all funded allocations.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)
variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}

open BitsTest
variable {r : Recorder} {e : Advantages} {P : Ω → Prop} {depth base : Nat}

public abbrev SampleRow (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (P : Ω → Prop) :=
  {u : Ω // d.law.support u ∧ P u ∧ ∃ body key, Cut.Source d plan q a z u body key}

@[expose] public def Hard (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (z : Advice d) (P : Ω → Prop) : Prop :=
  let subs := SampleRow d plan q a z P
  let data := fun u : subs => authorityInput d.game en.book u.val
  let candidate := fun u : subs => pick d plan en a z u.val
  ∀ width depth base, width ≤ 65535 → (∀ u, (candidate u).length ≤ width) →
    Affordable q width depth base → Difficult depth base data (bytes width candidate)

public theorem play (env : Conditional.Environment d plan en q)
    (ok : ¬ Hard d plan en q a z P) :
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
      ∀ u : SampleRow d plan q a z P, Cut.Wins d en player u.val := by
  let subs := SampleRow d plan q a z P
  let data := fun u : subs => authorityInput d.game en.book u.val
  let candidate := fun u : subs => pick d plan en a z u.val
  have existsEasy : ∃ width depth base, width ≤ 65535 ∧
      (∀ u, (candidate u).length ≤ width) ∧ Affordable q width depth base ∧
      Testable depth base data (bytes width candidate) := by
    apply Classical.byContradiction
    intro no
    exact ok fun w j k max fits paid =>
      difficult_iff.mpr fun easy => no ⟨w,j,k,max,fits,paid,easy⟩
  obtain ⟨width,depth,base,max,size,paid,easy⟩ := existsEasy
  have small (u : subs) : (data u).length ≤ q.endpoint :=
    Nat.le_trans (Nat.le_add_right _ _) (env.cost.size.material u.val u.property.1)
  obtain ⟨op,fee,works⟩ := build_answer env paid max small size easy
  refine ⟨⟨[],op⟩,⟨Nat.le_refl _,by change 0 + op.size ≤ q.work; rwa [Nat.zero_add]⟩,?_⟩
  intro u
  obtain ⟨body,key,src⟩ := u.property.2.2
  change (en.book u.val).Forgery (Oracle.eval op (data u)).left
  rw [works]
  exact (selected_edge env u.property.1 src).2.2.1

@[expose] public def Covers (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) (cells : Nat → Ω → Prop) :=
  ∀ u body key, d.law.support u → Cut.Source d plan q a z u body key →
    ∃ j, j < 16384 ∧ cells j u

public theorem conflict (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (large : Cut.Large d plan en q e a z) {cells : Nat → Ω → Prop}
    (all : Covers d plan q a z cells) :
    ∃ j, j < 16384 ∧ Hard d plan en q a z (cells j) := by
  apply Classical.byContradiction
  intro no
  have each (j : Nat) (hj : j < 16384) :=
    play (a := a) (z := z) (P := cells j) env (fun h => no ⟨j,hj,h⟩)
  let players (j : Nat) := if hj : j < 16384 then (each j hj).choose else
    (each 0 (by decide)).choose
  have ok (j : Nat) (hj : j < 16384) : Oracle.Eligible (q.limits 0) (players j) := by
    simp only [players,dite_eq_left hj]
    exact (each j hj).choose_spec.1
  obtain ⟨u,body,key,hw,src,_,miss⟩ := large.escape env ca players ok
  obtain ⟨j,hj,mem⟩ := all u body key hw src
  apply miss j hj
  simp only [players,dite_eq_left hj]
  exact (each j hj).choose_spec.2 ⟨u,hw,mem,body,key,src⟩

public theorem at_standard (env : Conditional.Environment d plan en q)
    (hard : Hard d plan en q a z P) :
    Difficult 4 210000
      (fun u : SampleRow d plan q a z P => authorityInput d.game en.book u.val)
      (bytes 16381 fun u => pick d plan en a z u.val) := by
  apply hard _ _ _ (by decide) _ (affordable env.cost (by decide))
  intro u
  obtain ⟨_,_,src⟩ := u.property.2.2
  exact (selected_edge env u.property.1 src).1

public theorem authorization_or_conflict (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) ∨
    ∃ (a : d.Attacker) (z : Advice d), Cut.Large d plan en q e a z ∧
      ∀ cells, Covers d plan q a z cells → ∃ j, j < 16384 ∧ Hard d plan en q a z (cells j) := by
  rcases Cut.authorization_or_large env v hr e with ok | ⟨a,z,large⟩
  · exact .inl ok
  exact .inr ⟨a,z,large,fun _ => conflict env ca large⟩

end TlsAuthentication.Foundations.Authority.Machine
