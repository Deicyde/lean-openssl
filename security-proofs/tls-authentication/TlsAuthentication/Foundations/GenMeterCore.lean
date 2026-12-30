module

public import TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Witness.UniformRngCore
import all tls.Random
import all HostComp

/-! # A metered invariant for the two live child generators

After the initial ticket and cookie requests, both child generators
are present and synchronized with their parent. At a fixed time the
meter bounds both reseed counters. A request of zero bytes leaves the
generators unchanged and still consumes its unit of meter allowance.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Spec.TlsConn Targets Witness.Site

public def Stable (now : Nat) (g : Rng) (fee : Nat) : Prop :=
  ∃ p i s k t, g = UniformRng.live now p i s k t ∧ i ≤ fee ∧ k ≤ fee

public theorem stable_draw {env : Env} {g : Rng} {fee n : Nat}
    (src : RandomSource) (ok : Stable env.now g fee) (room : fee + 1 + n ≤ 65536) :
    ∃ bs g', (g.draw env src n).run = .pure (some (bs,g')) ∧
      Stable env.now g' (fee + 1 + n) := by
  obtain ⟨p,i,s,k,t,rfl,hi,hk⟩ := ok
  let r := UniformRng.live env.now p i s k t
  by_cases zero : n = 0
  · subst n
    refine ⟨[],r,?_,p,i,s,k,t,rfl,by omega,by omega⟩
    cases src <;> rfl
  have width : 0 < n ∧ n < 2^16 := by omega
  cases src with
  | publicDrbg =>
    obtain ⟨v,s',step⟩ := UniformRng.steady env.primaryDrbgAddress env.now 5 i p s r
      false rfl rfl (by omega) n (by omega)
    exact ⟨v.toList,UniformRng.live env.now p (i+1) s' k t,
      UniformRng.draw_one (g := r) width rfl step,
      p,i+1,s',k,t,rfl,by omega,by omega⟩
  | privateDrbg =>
    obtain ⟨v,t',step⟩ := UniformRng.steady env.primaryDrbgAddress env.now 5 k p t r
      true rfl rfl (by omega) n (by omega)
    exact ⟨v.toList,UniformRng.live env.now p i s (k+1) t',
      UniformRng.draw_one (g := r) width rfl step,
      p,i,s,k+1,t',rfl,by omega,by omega⟩

attribute [local irreducible] Rng.draw

public theorem stable_start (env : Env) (host : Spec.Answers) :
    ∃ b₁ b₂ b₃ b₄ r s t g counts,
      (Rng.empty.draw env .publicDrbg 16).run.runFrom host (fun _ => 0) =
        (some (b₁,r),counts) ∧
      (r.draw env .privateDrbg 32).run = .pure (some (b₂,s)) ∧
      (s.draw env .privateDrbg 32).run = .pure (some (b₃,t)) ∧
      (t.draw env .privateDrbg 32).run = .pure (some (b₄,g)) ∧
      Stable env.now g 116 := by
  obtain ⟨tk,p,s,init⟩ := UniformRng.ticket host env
  have aligned := Recorder.ByteOnly.counters (p := (Rng.empty.draw env .publicDrbg 16).run)
    (Recorder.draw_bytes env Rng.empty .publicDrbg 16)
    host (n := fun _ => 0) (m := UniformRng.counter 0) rfl
  rw [init] at aligned
  obtain ⟨a,q,t,first⟩ := UniformRng.cookie env p s
  obtain ⟨b,u,second⟩ := UniformRng.private_draw env q s t 2 2 (by decide)
  obtain ⟨c,w,third⟩ := UniformRng.private_draw env q s u 2 3 (by decide)
  refine ⟨tk.toList,a.toList,b.toList,c.toList,_,_,_,_,
    ((Rng.empty.draw env .publicDrbg 16).run.runFrom host (fun _ => 0)).2,
    ?_,first,second,third,q,2,s,4,w,rfl,by decide,by decide⟩
  exact Prod.ext aligned rfl

end TlsAuthentication.Foundations.Generator.Machine
