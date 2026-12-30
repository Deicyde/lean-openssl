module

public import TlsAuthentication.Foundations.DrawChain
import all TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Targets.Client
import all Drbg
import all tls.Random
import all HostComp

/-!
# Length of the recorded generator replies

A successful generation returns a vector indexed by the requested byte
count. The wrapper concatenates these vectors in 65536-byte chunks. The
log checks the actual byte lists against this generator on every call.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Targets.Recorder Targets.Recorder.Progress Spec.TlsConn Composition Experiment

variable {addr : Vector UInt8 4} {now size : Nat} {priv : Bool}
  {g h : Rng} {bs : Bytes}

private theorem generated {x y : Spec.Drbg.Drbg (Spec.Drbg.CtrDrbg.State alg)}
    (gen : Spec.Drbg.generate mechanism x size [] = some (bs,y)) :
    bs.length = size := by
  unfold Spec.Drbg.generate at gen
  repeat' first | split at gen | contradiction
  obtain ⟨⟨out,st⟩,result,e⟩ := Option.map_eq_some_iff.mp gen
  change (Spec.Drbg.CtrDrbg.generate alg x.state size []).map
    (Prod.map Vector.toList id) = some (out,st) at result
  obtain ⟨⟨v,_⟩,_,pair⟩ := Option.map_eq_some_iff.mp result
  have eq : v.toList = bs := (congrArg Prod.fst pair).trans (congrArg Prod.fst e)
  rw [←eq,Vector.length_toList]

attribute [local irreducible] Spec.Drbg.generate Spec.Drbg.reseed Spec.Drbg.instantiate
  seedSource primaryRequest instantiatePrimary instantiateSecondary

private theorem secondary_size
    (ok : Returns (secondaryRequest addr now g priv size) (bs,h)) :
    bs.length = size := by
  unfold secondaryRequest at ok
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  dsimp only at ok
  split at ok
  · obtain ⟨⟨_,_⟩,_,ok⟩ := Progress.bind ok
    dsimp only at ok
    split at ok
    rotate_left
    · obtain ⟨_,bad,_⟩ := Progress.bind ok; exact (fail_ret bad).elim
    split at ok
    rotate_left
    · obtain ⟨_,bad,_⟩ := Progress.bind ok; exact (fail_ret bad).elim
    obtain ⟨⟨_,_⟩,_,last⟩ := Progress.bind ok
    dsimp only at last
    split at last
    · rename_i out drbg gen
      cases pure_ret last
      exact generated gen
    exact (fail_ret last).elim
  obtain ⟨⟨_,_⟩,_,last⟩ := Progress.bind ok
  dsimp only at last
  split at last
  · rename_i out drbg gen
    cases pure_ret last
    exact generated gen
  exact (fail_ret last).elim

private theorem chunks (ns : List Nat) (pre : Bytes)
    (ok : Returns (ns.foldlM (fun (out,rng) k => do
      let (more,rng) ← secondaryRequest addr now rng priv k
      pure (out ++ more,rng)) (pre,g)) (bs,h)) :
    bs.length = pre.length + ns.sum := by
  induction ns generalizing pre g with
  | nil =>
    rw [List.foldlM_nil] at ok
    cases pure_ret ok
    rfl
  | cons n ns ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨rest,mid⟩,first,tail⟩ := Progress.bind ok
    obtain ⟨⟨more,next⟩,step,ret⟩ := Progress.bind first
    cases pure_ret ret
    rw [ih _ tail,List.length_append,secondary_size step,List.sum_cons,Nat.add_assoc]

public theorem draw_length {env : Env} {s : RandomSource} {a : Spec.Answers} {i j : Count}
    (ok : (g.draw env s size).run.runFrom a i = (some (bs,h),j)) : bs.length = size := by
  have run : Returns (bytes env.primaryDrbgAddress env.now g (s == .privateDrbg) size) (bs,h) :=
    ⟨a,i,j,ok⟩
  unfold bytes at run
  obtain ⟨rng,_,body⟩ := Progress.bind run
  have len := chunks _ _ body
  have repeated (k : Nat) : (List.replicate k (2^16 : Nat)).sum = k * 65536 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
  rw [List.sum_append,repeated] at len
  split at len <;> simp only [List.sum_nil,List.sum_cons,List.length_nil] at len <;> omega

private theorem chain_length {env : Env} {a : Spec.Answers} {i : Count} {xs : List Reply}
    (chain : Chain env a g i xs h) : ∀ x ∈ xs, x.2.length = x.1.2 := by
  induction chain with
  | nil => simp
  | ask ok _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact draw_length ok
    exact ih x later

public theorem logged_length {r : Recorder} {host : Spec.Host} {i : Nat}
    {s last : Spec.TlsConn.State} {log : List (Call × Result)} {t : Trace}
    (ok : Logged r addr host i s log last t) :
    ∀ x ∈ replies t, x.2.length = x.1.2 := by
  induction ok with
  | nil => intro x hx; cases hx
  | cons _ _ _ _ random _ _ ih =>
    intro x hx
    rw [replies_append] at hx
    exact (List.mem_append.mp hx).elim (chain_length (chain_of_run random) x) (ih x)

end TlsAuthentication.Foundations.Generator.Machine
