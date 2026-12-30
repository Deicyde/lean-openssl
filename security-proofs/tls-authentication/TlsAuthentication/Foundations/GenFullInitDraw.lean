module

public import TlsAuthentication.Foundations.DrawChain
import all TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp

/-!
# The three generator slots stay populated

A successful primary request preserves the child slots. The secondary
request checks that the primary slot is present after reseeding, then
updates only its own child. This holds for every chunk of a draw.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Targets.Recorder Targets.Recorder.Progress Spec.TlsConn Composition Experiment

@[expose] public def Populated (g : Rng) : Prop :=
  g.primary ≠ none ∧ g.pub ≠ none ∧ g.priv ≠ none

variable {addr : Vector UInt8 4} {now n : Nat} {priv : Bool} {g h : Rng} {bs : Bytes}

attribute [local irreducible] Spec.Drbg.generate Spec.Drbg.reseed Spec.Drbg.instantiate
  seedSource primaryRequest instantiatePrimary instantiateSecondary

private theorem populated_set (full : Populated g) (b : Bool) (d : Spec.TlsConn.Drbg) :
    Populated (g.setSecondary b d) := by
  cases b
  · exact ⟨full.1,Option.some_ne_none _,full.2.2⟩
  · exact ⟨full.1,full.2.1,Option.some_ne_none _⟩

private theorem populated_secondary (full : Populated g)
    (ok : Returns (secondaryRequest addr now g priv n) (bs,h)) : Populated h := by
  unfold secondaryRequest at ok
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  dsimp only at ok
  split at ok
  · obtain ⟨⟨_,mid⟩,req,rest⟩ := Progress.bind ok
    dsimp only at rest
    split at rest
    rotate_left
    · obtain ⟨_,bad,_⟩ := Progress.bind rest; exact (fail_ret bad).elim
    split at rest
    rotate_left
    · obtain ⟨_,bad,_⟩ := Progress.bind rest; exact (fail_ret bad).elim
    rename_i parent hp
    obtain ⟨_,step,last⟩ := Progress.bind rest
    cases pure_ret step
    dsimp only at last
    split at last
    · cases pure_ret last
      obtain ⟨pub,pvt⟩ := Progress.primary_request req
      apply populated_set
      exact ⟨by rw [hp]; exact Option.some_ne_none _,by rw [← pub]; exact full.2.1,
        by rw [← pvt]; exact full.2.2⟩
    exact (fail_ret last).elim
  obtain ⟨_,step,last⟩ := Progress.bind ok
  cases pure_ret step
  dsimp only at last
  split at last
  · cases pure_ret last
    exact populated_set full _ _
  exact (fail_ret last).elim

private theorem populated_chunks (ns : List Nat) (pre : Bytes) (full : Populated g)
    (ok : Returns (ns.foldlM (fun (out,rng) k => do
      let (more,rng) ← secondaryRequest addr now rng priv k
      pure (out ++ more,rng)) (pre,g)) (bs,h)) : Populated h := by
  induction ns generalizing pre g with
  | nil =>
    rw [List.foldlM_nil] at ok
    cases pure_ret ok
    exact full
  | cons n ns ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨_,_⟩,first,tail⟩ := Progress.bind ok
    obtain ⟨⟨_,_⟩,step,ret⟩ := Progress.bind first
    cases pure_ret ret
    exact ih _ (populated_secondary full step) tail

public theorem populated_draw {env : Env} {src : RandomSource} {a : Spec.Answers} {i j : Count}
    (full : Populated g) (ok : (g.draw env src n).run.runFrom a i = (some (bs,h),j)) :
    Populated h := by
  have run : Returns (bytes env.primaryDrbgAddress env.now g (src == .privateDrbg) n) (bs,h) :=
    ⟨a,i,j,ok⟩
  unfold bytes at run
  obtain ⟨rng,init,body⟩ := Progress.bind run
  rcases Progress.child_setup init with rfl | ⟨absent,_⟩
  · exact populated_chunks _ _ full body
  unfold Rng.secondary at absent
  split at absent
  · exact (full.2.2 absent).elim
  exact (full.2.1 absent).elim

public theorem populated_chain {env : Env} {a : Spec.Answers} {i : Count} {xs : List Reply}
    (full : Populated g) (chain : Chain env a g i xs h) : Populated h := by
  induction chain with
  | nil => exact full
  | ask ok _ ih => exact ih (populated_draw full ok)

public theorem populated_logged {r : Recorder} {host : Spec.Host} {i : Nat}
    {s last : Spec.TlsConn.State} {log : List (Call × Result)} {t : Trace}
    (full : Populated s.rng) (logged : Logged r addr host i s log last t) :
    Populated last.rng := by
  induction logged with
  | nil => exact full
  | cons _ _ _ _ random _ _ ih => exact ih (populated_chain full (chain_of_run random))

end TlsAuthentication.Foundations.Generator.Machine
