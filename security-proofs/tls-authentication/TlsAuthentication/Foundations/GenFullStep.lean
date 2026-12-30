module

public import TlsAuthentication.Foundations.GenFullChild
public import TlsAuthentication.Foundations.GenFullCopy
import all TlsAuthentication.Foundations.GenFullChild
import all TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Witness.UniformRngCore
import all tls.Random
import all Drbg
import all HostComp

/-! # At most one draw using host randomness per pair of flights after successful setup -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Targets.Recorder Targets.Recorder.Progress Spec.TlsConn
open Witness.Site
open Spec (HostComp HostOp Answers)
variable {now left n : Nat} {g h : Rng} {p d : Spec.TlsConn.Drbg}
  {priv : Bool} {addr : Vector UInt8 4} {bs : Bytes}

attribute [local irreducible] Spec.Drbg.generate Spec.Drbg.reseed Spec.Drbg.instantiate
  seedSource primaryRequest instantiatePrimary instantiateSecondary secondaryRequest

public theorem copy_step (env : Env) : CopyStep env (fun g left => AfterRead env.now left g) := by
  intro g h src n bs host start m left full width short ok
  let priv := src == RandomSource.privateDrbg
  have run : Returns (bytes env.primaryDrbgAddress env.now g priv n) (bs,h) :=
    ⟨host,start,m,ok⟩
  have present : g.secondary priv ≠ none := by
    unfold Rng.secondary
    split
    · exact full.2.2
    exact full.2.1
  have same : (instantiateSecondary env.primaryDrbgAddress env.now g priv).run =
      .pure (some g) := by
    unfold instantiateSecondary
    cases eq : g.secondary priv with
    | some => rfl
    | none => exact (present eq).elim
  unfold bytes at run
  obtain ⟨rng,init,body⟩ := Progress.bind run
  rcases Progress.child_setup init with rfl | ⟨absent,_⟩
  · simp only [Nat.div_eq_of_lt width.2,Nat.mod_eq_of_lt width.2,Nat.ne_of_gt width.1,
      ite_false,List.replicate_zero,List.nil_append,List.foldlM_cons,List.foldlM_nil] at body
    obtain ⟨_,first,last⟩ := Progress.bind body
    cases pure_ret last
    obtain ⟨⟨_,_⟩,req,ret⟩ := Progress.bind first
    cases pure_ret ret
    rcases child_shape short req with ⟨step,rest⟩ | active
    · exact .inl ⟨UniformRng.draw_one width same step,rest⟩
    exact .inr active
  exact (present absent).elim

end TlsAuthentication.Foundations.Generator.Machine
