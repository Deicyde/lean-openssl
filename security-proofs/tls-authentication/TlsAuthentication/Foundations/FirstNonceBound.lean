module

public import TlsAuthentication.Foundations.GeneratorMatch
public import TlsAuthentication.Foundations.NonceCover
import TlsAuthentication.Witness.Dispersion

/-!
# A one-query bound on the real reference generator

The list is fixed before sampling. The tester compares the entire
success reply, including the flag, so a failed setup or rejected draw
cannot cause a false match on the ideal tape.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {k width : Nat}
  {xs : List Bytes} {ε : Rat}

attribute [local irreducible] Test Oracle.run query

@[expose] public def InList (d : Deployment Ω S) (k : Nat) (xs : List Bytes) (ω : Ω) : Prop :=
  ∃ bs ∈ xs, FirstRequest d ω bs k

public theorem list_bound_of_width (draws : 32 ≤ q.draws)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (work : Match.budget k width xs.length ≤ q.work)
    (lengths : ∀ bs ∈ xs, bs.length = 32) :
    d.law.probability (InList d k xs) ≤ (xs.length : Rat) / 256^32 + ε := by
  let n := q.draws - 32
  let law := trialLaw d.law n
  let player := Match.player k width xs
  have long := draws
  have split : 32 + n = q.draws := Nat.add_sub_of_le long
  have joint : Product d.law law Prod.fst tape q.generator.bytesPerPart := by
    change Product _ _ _ _ q.draws
    exact split ▸ trial_product d.law n
  have tapeSize (x : Trial Ω) (hx : law.support x) : 32 ≤ (tape x).length :=
    Nat.le_trans long (Nat.le_of_eq (joint.1.1 x hx).symm)
  have price : Oracle.Eligible q.generator player :=
    ⟨Nat.le_trans (by decide : 1 ≤ 32) long,Nat.le_trans (Match.cost_bound k width xs) work⟩
  have changeGame := (gen law Prod.fst _ joint player price).1
  have ideal : law.probability (fun x => Test d plan en x.1 player true (tape x)) ≤
      (xs.length : Rat) / 256^32 := by
    have sub := law.probability_le_add
      (P := fun x => Test d plan en x.1 player true (tape x))
      (Q := fun x => x.2.1 ∈ xs) (Bad := fun _ => False) (by
        intro x hx _ hit
        obtain ⟨hw,len,_⟩ := (trial_support _ _ _).mp hx
        have found := Match.ideal (layout _ hw) (tapeSize x hx) lengths hit
        rwa [tape,List.take_left' len] at found)
    rw [law.probability_false,Rat.add_zero] at sub
    refine Rat.le_trans sub ?_
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := 32) (by decide : (0 : Rat) < 256))
    rw [Rat.div_mul_cancel (by decide +kernel : (256 : Rat)^32 ≠ 0)]
    exact Witness.uniform_cover (nonce_uniform d.law n) (· ∈ xs) xs (fun _ _ h => h)
  have real := law.probability_le_add
    (P := fun x => InList d k xs x.1)
    (Q := fun x => Test d plan en x.1 player false (tape x))
    (Bad := fun _ => False) (by
      rintro x hx _ ⟨bs,mem,req⟩
      exact Match.real req (layout _ ((trial_support _ _ _).mp hx).1) (tapeSize x hx) mem)
  rw [law.probability_false,Rat.add_zero] at real
  rw [← joint.2.1]
  exact Rat.le_trans real (Rat.le_trans changeGame (Rat.add_le_add_right.mpr ideal))

public theorem list_bound (cost : Adequate d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (work : Match.budget k width xs.length ≤ q.work)
    (lengths : ∀ bs ∈ xs, bs.length = 32) :
    d.law.probability (InList d k xs) ≤ (xs.length : Rat) / 256^32 + ε :=
  list_bound_of_width (Nat.le_trans (by decide) cost.draws) gen layout work lengths

public theorem singleton_bound (cost : Adequate d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (within : k ≤ d.limits.rounds) (bs : Bytes) (len : bs.length = 32) :
    d.law.probability (fun ω => FirstRequest d ω bs k) ≤ 1 / 256^32 + ε := by
  obtain ⟨u,hu⟩ := d.law.exists_support
  have size := Probe.width_bound cost (plan := plan) (en := en) hu
  rw [layout u hu] at size
  have upper := list_bound (xs := [bs]) cost gen layout
    (Match.singleton_fits cost within size) (by simp [len])
  have same : InList d k [bs] = fun ω => FirstRequest d ω bs k := by
    funext ω
    simp [InList]
  simpa only [same,List.length_singleton,
    show ((1 : Nat) : Rat) = 1 from rfl] using upper

end TlsAuthentication.Foundations.Generator
