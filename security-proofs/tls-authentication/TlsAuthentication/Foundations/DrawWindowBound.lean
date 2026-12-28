module

public import TlsAuthentication.Foundations.DrawWindowCost
import all TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Witness.Dispersion

/-!
# The same interval test in the two original games

The maximum number of full ideal nonces is proved using the uniform
measure. The list witnessing this count is never included in the player.
-/

namespace TlsAuthentication.Foundations.Generator.Window
open Targets Composition Witness Spec.TlsConn Origins
open Targets.Recorder (instrument actual)
open scoped Classical
attribute [local irreducible] Witness.bytes

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {width start n : Nat} {xs : List Bytes} {a : d.Attacker}
  {e : Advantages} {T : Dictionary.Predicate} {l : Limits} {ε : Rat}

/-- Turn a counting measure into a list of precisely that cardinality. -/
private theorem enumerate (P : Bytes → Prop) (ys : List Bytes) :
    ∃ zs : List Bytes, zs.length = hits 32 P ys ∧
      ∀ t ∈ ys, t.length = 32 → P t → t ∈ zs := by
  induction ys generalizing P with
  | nil => exact ⟨[],rfl,fun _ h => nomatch h⟩
  | cons y ys ih =>
    obtain ⟨zs,size,mem⟩ := ih (fun t => P t ∧ t ≠ y)
    by_cases good : P y ∧ y.length = 32
    · refine ⟨y :: zs,by rw [hits,ite_eq_left good,List.length_cons,size,Nat.add_comm],?_⟩
      intro t ht len ok
      by_cases same : t = y
      · exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons.mpr (.inr (mem t ((List.mem_cons.mp ht).resolve_left same) len ⟨ok,same⟩))
    · refine ⟨zs,by rw [hits,ite_eq_right good,Nat.zero_add,size],?_⟩
      intro t ht len ok
      have diff : t ≠ y := fun eq => good (eq ▸ And.intro ok len)
      exact mem t ((List.mem_cons.mp ht).resolve_left diff) len ⟨ok,diff⟩

public theorem of_mass {P : Bytes → Prop} (small : (Witness.bytes 32).probability P ≤ ε) :
    PaidSlice l ε P := by
  let ys := (Witness.bytes 32).weights.map Prod.fst
  have all (t : Bytes) (len : t.length = 32) : t ∈ ys := by
    obtain ⟨w,hw,_⟩ := (bytes_support _ _).mpr len
    exact List.mem_map.mpr ⟨(t,w),hw,rfl⟩
  have eq : (Witness.bytes 32).probability P * (256 : Rat)^32 = (hits 32 P ys : Rat) :=
    uniform_count (bytes_uniform 32) P ys (fun t ht _ => all t ((bytes_support _ _).mp ht))
  obtain ⟨zs,size,mem⟩ := enumerate P ys
  refine .inl ⟨zs,?_,fun t len => mem t (all t len) len⟩
  rw [size,← eq]
  exact Rat.mul_le_mul_of_nonneg_right small (by decide +kernel)

public theorem slice (inside : start+n ≤ 32) (small : (xs.length : Rat) ≤ ε * 256^n) :
    PaidSlice l ε (fun bs => part start n bs ∈ xs) := by
  apply of_mass
  have u := ((ShareCases.constant (bytes_uniform 32)).interval start n inside).uniform
  have bound := uniform_cover u (· ∈ xs) xs (fun _ _ h => h)
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans bound small)
    (Rat.pow_pos (n := n) (by decide : (0:Rat) < 256))

public theorem counted (env : Conditional.Environment d plan en q)
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (inside : start+n ≤ 32) (lengths : ∀ t ∈ xs, t.length = n)
    (cost : charge width n xs.length ≤ q.work) (small : (xs.length : Rat) ≤ e.hash * 256^n)
    (cover : CoversFlight d plan en q (instrument actual) a T
      (fun _ bs => part start n bs ∈ xs)) :
    Counted d plan en q e (instrument actual) a T (e.generator + 2 * e.hash) := by
  refine .inr ⟨Rat.le_refl,_,eligible env.cost inside cost,fun u hu => rejects (layout u hu),?_,?_⟩
  · intro u hu
    have paid := slice (l := q.limits 1) inside small
    exact ⟨_,_,paid,paid,fun bs len hit =>
      .inl ((accepts (layout u hu) len inside lengths).mp hit)⟩
  · intro u hu ok v run yes fresh last t b w cap hit
    exact (accepts (layout u hu) (firstRandom_length cap) inside lengths).mpr
      (cover u hu ok v run yes fresh last t b w cap hit)

public theorem calibrated (env : Conditional.Environment d plan en Calibration.resources)
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (inside : start+8 ≤ 32) {target : Bytes} (len : target.length = 8)
    (cover : CoversFlight d plan en Calibration.resources (instrument actual) a T
      (fun _ bs => part start 8 bs = target)) :
    Counted d plan en Calibration.resources Calibration.errors (instrument actual) a T
      (Calibration.errors.generator + 2 * Calibration.errors.hash) := by
  obtain ⟨u,hu⟩ := d.law.exists_support
  have size := Probe.width_bound env.cost (plan := plan) (en := en) hu
  rw [layout u hu] at size
  have fits := Match.singleton_fits env.cost (k := 1) (Nat.le_trans (by decide) env.cost.depth) size
  exact counted (xs := [target]) env layout inside (by simp [len])
    (Nat.le_trans (cheaper (by decide) width 1) fits) (by change (1:Rat) ≤ _; decide +kernel)
    (by simpa only [List.mem_singleton] using cover)

end TlsAuthentication.Foundations.Generator.Window
