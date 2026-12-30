module

public import TlsAuthentication.Foundations.GenExecPosition
public import TlsAuthentication.Foundations.GenFullIndexCore
import all TlsAuthentication.Foundations.DrawSwap
import all TlsAuthentication.Foundations.IndepSign
import all TlsAuthentication.Targets.Client

/-!
# Placing host randomness at the selected request

Every host grid occurs on the support at fixed enrollment and initial
server state. For probability transport the row selectors may additionally
depend on the setup row. The transposition fixes that row, so both selectors
retain their values on a second application.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {u : Ω} {P Q : Ω → Prop}

public theorem grid_supported (coins : IndependentCoins d plan en)
    (hu : d.law.support u) (grid : HostGrid d) :
    ∃ v, d.law.support v ∧ en.seed u = en.seed v ∧ d.initial u = d.initial v ∧
      hostGrid d v = grid := by
  classical
  let E := fun seed state => en.seed u = seed ∧ d.initial u = state
  let event := fun v => E (en.seed v) (d.initial v)
  have pos : 0 < d.law.mass event := by
    obtain ⟨k,mem,positive⟩ := hu
    have yes : event u := ⟨rfl,rfl⟩
    exact List.sum_pos_iff_exists_pos_nat.mpr
      ⟨k,List.mem_map.mpr ⟨(u,k),mem,ite_eq_left yes⟩,positive⟩
  have nonzero : 0 < d.law.probability event :=
    Rat.mul_pos (Rat.natCast_pos.mpr pos) (Rat.inv_pos.mpr d.law.total_pos)
  apply Classical.byContradiction
  intro no
  have eq := coins.host_given E grid
  have absent := d.law.probability_of_disjoint_support
    (fun v => E (en.seed v) (d.initial v) ∧ hostGrid d v = grid)
    (fun v hv hit => no ⟨v,hv,hit.1.1,hit.1.2,hit.2⟩)
  rw [absent,Rat.zero_mul] at eq
  exact (Rat.lt_iff_le_and_ne.mp nonzero).2 eq

/-- Place the original selected row at position one and any prescribed row
at position two. Only support, not a probability comparison, is claimed. -/
public theorem positioned_second (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (hu : d.law.support u) (row : Fin d.limits.bytesPerPart → UInt8) :
    ∃ v, d.law.support v ∧ Positioned d en a u v ∧
      ∀ j : Fin d.limits.bytesPerPart, d.host v 2 .randomByte j.val = row j := by
  have depth := env.cost.depth
  let first : Fin (d.limits.rounds+1) := ⟨1,by omega⟩
  let second : Fin (d.limits.rounds+1) := ⟨2,by omega⟩
  let src := selected d en a (en.seed u) (d.initial u) first
  let grid : HostGrid d := fun i =>
    if i = second then row else if i = first then hostGrid d u src else hostGrid d u i
  obtain ⟨v,hv,seed,initial,eq⟩ := grid_supported env.coins hu grid
  refine ⟨v,hv,⟨seed,initial,?_,?_⟩,?_⟩
  · intro j hj
    have cell := congrFun (congrFun eq 0) ⟨j,hj⟩
    have a : (0 : Fin (d.limits.rounds+1)) ≠ second := fun h =>
      (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
    have b : (0 : Fin (d.limits.rounds+1)) ≠ first := fun h =>
      (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
    simp only [grid,ite_eq_right a,ite_eq_right b] at cell
    exact cell.symm
  · intro i pos bound chosen j hj
    have cell := congrFun (congrFun eq first) ⟨j,hj⟩
    have distinct : first ≠ second := fun h =>
      (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val h)
    subst i
    simp only [grid,ite_eq_right distinct,ite_true,src,selected,
      dite_eq_left (And.intro pos bound)] at cell
    exact cell.symm
  intro j
  have cell := congrFun (congrFun eq second) j
  simp only [grid,ite_true] at cell
  exact cell

private def transpose (n i k : Nat) (j : Fin (n+1)) : Fin (n+1) :=
  if h : 0 < i ∧ i ≤ n ∧ 0 < k ∧ k ≤ n then
    flipRows ⟨k,Nat.lt_succ_of_le h.2.2.2⟩ ⟨i,Nat.lt_succ_of_le h.2.1⟩ j
  else j

private theorem transpose_twice (n i k : Nat) (j : Fin (n+1)) :
    transpose n i k (transpose n i k j) = j := by
  unfold transpose
  split
  · exact twice _ _ _
  rfl

private theorem transpose_zero (n i k : Nat) : transpose n i k 0 = 0 := by
  unfold transpose
  split
  · rename_i h
    have a : (0 : Fin (n+1)) ≠ ⟨k,Nat.lt_succ_of_le h.2.2.2⟩ :=
      fun eq => Nat.ne_of_lt h.2.2.1 (congrArg Fin.val eq)
    have b : (0 : Fin (n+1)) ≠ ⟨i,Nat.lt_succ_of_le h.2.1⟩ :=
      fun eq => Nat.ne_of_lt h.1 (congrArg Fin.val eq)
    simp only [flipRows,ite_eq_right a,ite_eq_right b]
  rfl

/-- Exchange two post-setup host rows selected using only the enrollment,
initial server state and setup bytes. Invalid indices leave the grid intact. -/
public theorem relabel_first (env : Conditional.Environment d plan en q)
    (source dest : Bytes → S → (Fin d.limits.bytesPerPart → UInt8) → Nat)
    (step : ∀ u v, d.law.support u → d.law.support v → en.seed u = en.seed v →
      d.initial u = d.initial v → setupRow d u = setupRow d v →
      (let i := source (en.seed u) (d.initial u) (setupRow d u)
       let k := dest (en.seed u) (d.initial u) (setupRow d u)
       0 < i → i ≤ d.limits.rounds → 0 < k → k ≤ d.limits.rounds →
         ∀ j, j < d.limits.bytesPerPart →
           d.host u i .randomByte j = d.host v k .randomByte j) →
      P u → Q v) :
    d.law.probability P ≤ d.law.probability Q := by
  let swap := fun seed state (g : HostGrid d) j =>
    g (transpose d.limits.rounds (source seed state (g 0)) (dest seed state (g 0)) j)
  apply env.coins.host_relabel swap
  · intro seed state grid
    funext j
    simp only [swap,transpose_zero,transpose_twice]
  intro u v hu hv seed state eq
  apply step u v hu hv seed state
  · have setup := congrFun eq 0
    simp only [swap,transpose_zero] at setup
    exact setup
  intro i k hi li hk lk j hj
  let target : Fin (d.limits.rounds+1) := ⟨k,Nat.lt_succ_of_le lk⟩
  have cell := congrFun (congrFun eq target) ⟨j,hj⟩
  change hostGrid d u (transpose d.limits.rounds i k target) ⟨j,hj⟩ =
    hostGrid d v target ⟨j,hj⟩ at cell
  have ok : 0 < i ∧ i ≤ d.limits.rounds ∧ 0 < k ∧ k ≤ d.limits.rounds := ⟨hi,li,hk,lk⟩
  simp only [transpose,dite_eq_left ok,flipRows,target,ite_true] at cell
  exact cell

end TlsAuthentication.Foundations.Generator.Machine
