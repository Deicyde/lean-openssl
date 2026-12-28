module

public import TlsAuthentication.Foundations.DrawWindowCount
import all TlsAuthentication.Foundations.DrawBound
import all TlsAuthentication.Foundations.GeneratorMatch
import all TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Foundations.SessionUnion
import TlsAuthentication.Witness.Dispersion
import all tls.Random
import all HostComp
import all Partial

/-!
# Window probabilities using only the original generator game

An arbitrary supported event suffices if it implies a successful first
request in host part one with a listed window. In particular, one may
quantify over all network programs inside this event.
-/

namespace TlsAuthentication.Foundations.Generator.Window
open Targets Composition Circuit Spec.TlsConn Origins

attribute [local irreducible] Test Rng.setup Rng.draw query

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {width start n : Nat} {xs : List Bytes} {ε : Rat} {P : Ω → Prop}

public theorem probability (draws : 32 ≤ q.draws)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (layout : ∀ u, d.law.support u → (Probe.aux d plan en u).length = width)
    (inside : start+n ≤ 32) (lengths : ∀ t ∈ xs, t.length = n)
    (cost : charge width n xs.length ≤ q.work)
    (req : ∀ u, d.law.support u → P u → ∃ bs, FirstRequest d u bs 1 ∧ part start n bs ∈ xs) :
    d.law.probability P ≤ (xs.length : Rat) / 256^n + ε := by
  let k := q.draws - 32
  let law := trialLaw d.law k
  let c := final width start n xs
  let yes := fun flag (x : Trial Ω) => Test d plan en x.1 (detector c) flag (tape (x : Trial Ω))
  have prod : Product d.law law Prod.fst tape q.generator.bytesPerPart := by
    have split : 32 + k = q.draws := Nat.add_sub_of_le draws
    change Product _ _ _ _ q.draws
    exact split ▸ trial_product d.law k
  have work : Oracle.Eligible q.generator (detector c) :=
    eligible_of_draws (Nat.le_trans (by decide) draws) inside cost
  have gap : law.probability (yes false) ≤ law.probability (yes true) + ε :=
    (gen _ _ _ prod _ work).1
  have real : d.law.probability P ≤ law.probability (yes false) := by
    rw [← prod.2.1 P]
    apply Origins.event_le
    intro x hx hit
    have hu := ((trial_support _ _ _).mp hx).1
    obtain ⟨bs,first,mem⟩ := req _ hu hit
    obtain ⟨rng,setup,replies⟩ := first.replies
    have long : 32 ≤ (tape x).length := by
      have len : (tape x).length = q.draws := prod.1.1 x hx
      rwa [len]
    have reply : (query d x.1 false {rng,ideal := tape x} (Probe.request 1)).2 =
        true :: octets bs := replies _ long false
    apply (Generator.decision _ _ _ _ _ _ _ setup).mpr
    rw [reply]
    exact (accepts (layout _ hu) first.1 inside lengths).mpr mem
  refine Rat.le_trans real (Rat.le_trans gap (Rat.add_le_add_right.mpr ?_))
  have uniform := ((ShareCases.constant (nonce_uniform d.law k)).interval start n inside).uniform
  have count : law.probability (fun x => part start n x.2.1 ∈ xs) ≤
      (xs.length : Rat) / 256^n := by
    have pos := Rat.pow_pos (n := n) (by decide : (0 : Rat) < 256)
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp pos).2.symm]
    exact Witness.uniform_cover uniform (· ∈ xs) xs (fun _ _ h => h)
  refine Rat.le_trans ?_ count
  apply Origins.event_le
  rintro ⟨u,bs,rest⟩ hx hit
  obtain ⟨hu,len,_⟩ := (trial_support _ _ _).mp hx
  change Test d plan en u (detector c) true (bs ++ rest) at hit
  cases setup : (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩
      (d.publicInput u).cfg).run.run (d.host u 0) with
  | loops => simp only [Test,setup] at hit
  | done rng =>
    have read := (Generator.decision _ _ _ _ _ _ _ setup).mp hit
    rcases Match.ideal_reply d u rng (bs ++ rest) 1 with fail | ok
    · rw [fail] at read
      exact (rejects (layout _ hu) read).elim
    · rw [ok,List.take_left' len] at read
      exact (accepts (layout _ hu) len inside lengths).mp read

end TlsAuthentication.Foundations.Generator.Window
