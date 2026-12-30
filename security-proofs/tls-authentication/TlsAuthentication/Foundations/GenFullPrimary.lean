module

public import TlsAuthentication.Foundations.GenFullPost
import all TlsAuthentication.Foundations.GenFullPost
import all TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Witness.UniformRngCore
import all tls.Random
import all Drbg
import all HostComp

/-! # The primary request either advances locally or refreshes its clock and counter -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Targets.Recorder Targets.Recorder.Progress Spec.TlsConn
open Witness.Site
open Spec (HostComp HostOp Answers)
variable {now left n : Nat} {g h : Rng} {p d : Spec.TlsConn.Drbg}
  {priv : Bool} {addr : Vector UInt8 4} {bs : Bytes}

attribute [local irreducible] Spec.Drbg.generate Spec.Drbg.reseed Spec.Drbg.instantiate
  seedSource primaryRequest instantiatePrimary instantiateSecondary secondaryRequest

private theorem tick_generate {σ : Type} {mech : Spec.Drbg.Mechanism σ} {x y : Spec.Drbg.Drbg σ}
    {extra : Bytes} (eq : Spec.Drbg.generate mech x n extra = some (bs,y)) :
    y.reseedCounter = x.reseedCounter + 1 := by
  unfold Spec.Drbg.generate at eq
  repeat' first | split at eq | contradiction
  obtain ⟨⟨_,_⟩,_,pair⟩ := Option.map_eq_some_iff.mp eq
  cases pair
  rfl

private theorem tick_reseed {σ : Type} {mech : Spec.Drbg.Mechanism σ} {x y : Spec.Drbg.Drbg σ}
    {extra : Bytes} (eq : Spec.Drbg.reseed mech x bs extra = some y) :
    y.reseedCounter = 1 := by
  unfold Spec.Drbg.reseed at eq
  repeat' first | split at eq | contradiction
  obtain ⟨_,_,pair⟩ := Option.map_eq_some_iff.mp eq
  cases pair
  rfl

private theorem primary_shape {extra : Bytes}
    (parent : g.primary = some p)
    (ok : Returns (primaryRequest addr now g n extra) (bs,h)) :
    ∃ q, h = {g with primary := some q} ∧
      (((primaryRequest addr now g n extra).run = .pure (some (bs,h)) ∧
        q.time = p.time ∧ q.drbg.reseedCounter = p.drbg.reseedCounter+1 ∧ q.count = p.count) ∨
       (due p primaryInterval primaryTimeInterval now = true ∧ q.time = now ∧
         q.drbg.reseedCounter = 2)) := by
  unfold primaryRequest at ok ⊢
  rw [parent] at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · rename_i check
    obtain ⟨_,_,rest⟩ := Progress.bind ok
    split at rest
    · rename_i drbg reseeded
      obtain ⟨_,seeded,last⟩ := Progress.bind rest
      cases pure_ret seeded
      dsimp only at last
      split at last
      · rename_i out state gen
        cases pure_ret last
        refine ⟨_,rfl,.inr ⟨check,rfl,?_⟩⟩
        exact (tick_generate gen).trans (congrArg (· + 1) (tick_reseed reseeded))
      exact (fail_ret last).elim
    obtain ⟨_,bad,_⟩ := Progress.bind rest
    exact (fail_ret bad).elim
  rename_i check
  obtain ⟨_,step,last⟩ := Progress.bind ok
  cases pure_ret step
  dsimp only at last
  split at last
  · rename_i out state gen
    cases pure_ret last
    refine ⟨_,rfl,.inl ⟨?_,rfl,tick_generate gen,rfl⟩⟩
    rw [ite_eq_right check]
    refine UniformRng.pure_bind (a := (p,extra)) rfl ?_
    dsimp only
    rw [gen]
    rfl
  exact (fail_ret last).elim

end TlsAuthentication.Foundations.Generator.Machine
