module

public import TlsAuthentication.Foundations.GenFullPrimary
import all TlsAuthentication.Foundations.GenFullPrimary
import all TlsAuthentication.Foundations.GenFullPost
import all TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Witness.UniformRngCore
import all tls.Random
import all Drbg
import all HostComp

/-! # Each successful secondary request preserves or starts the interval without host reads -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Targets.Recorder Targets.Recorder.Progress Spec.TlsConn
open Witness.Site
open Spec (HostComp HostOp Answers)
variable {now left n : Nat} {g h : Rng} {p d : Spec.TlsConn.Drbg}
  {priv : Bool} {addr : Vector UInt8 4} {bs : Bytes}

attribute [local irreducible] Spec.Drbg.generate Spec.Drbg.reseed Spec.Drbg.instantiate
  seedSource primaryRequest instantiatePrimary instantiateSecondary secondaryRequest

private theorem child_shape (short : left ≤ 2048)
    (ok : Returns (secondaryRequest addr now g priv n) (bs,h)) :
    ((secondaryRequest addr now g priv n).run = .pure (some (bs,h)) ∧
      (AfterRead now (left+1) g → AfterRead now left h)) ∨
    (¬ AfterRead now (left+1) g ∧ AfterRead now left h) := by
  unfold secondaryRequest at ok ⊢
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  rename_i d old
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  rename_i p parent
  dsimp only at ok ⊢
  split at ok
  · rename_i check
    obtain ⟨⟨e,mid⟩,req,rest⟩ := Progress.bind ok
    obtain ⟨q,rfl,shape⟩ := primary_shape parent req
    dsimp only at rest
    split at rest
    rotate_left
    · obtain ⟨_,bad,_⟩ := Progress.bind rest; exact (fail_ret bad).elim
    rename_i drbg seeded
    obtain ⟨_,step,last⟩ := Progress.bind rest
    cases pure_ret step
    dsimp only at last
    split at last
    · rename_i out state gen
      cases pure_ret last
      have low : state.reseedCounter = 2 :=
        (tick_generate gen).trans (congrArg (· + 1) (tick_reseed seeded))
      rcases shape with ⟨localRun,time,tick,count⟩ | ⟨yes,time,counter⟩
      · refine .inl ⟨?_,fun h => renewed short h parent old check time tick count rfl rfl low⟩
        rw [ite_eq_left check]
        refine UniformRng.pure_bind localRun ?_
        dsimp only
        rw [seeded]
        dsimp only
        refine UniformRng.pure_bind rfl ?_
        dsimp only
        rw [gen]
        rfl
      refine .inr ⟨?_,refreshed short rfl time (Nat.le_of_eq counter) rfl rfl low⟩
      intro ready
      rw [ready.parent parent] at yes
      contradiction
    exact (fail_ret last).elim
  rename_i check
  obtain ⟨_,step,last⟩ := Progress.bind ok
  cases pure_ret step
  dsimp only at last
  split at last
  · rename_i out state gen
    cases pure_ret last
    refine .inl ⟨?_, fun h => h.advance parent old (tick_generate gen)⟩
    rw [ite_eq_right check]
    refine UniformRng.pure_bind (a := (d,g)) rfl ?_
    dsimp only
    rw [gen]
    rfl
  exact (fail_ret last).elim

end TlsAuthentication.Foundations.Generator.Machine
