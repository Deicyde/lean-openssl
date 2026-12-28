module

public import TlsAuthentication.Foundations.DrawOracle
import all TlsAuthentication.Connect
import all tls.Random
import all Drbg
import all HostComp

/-!
# Counters of successful single-chunk draws

Only counters are compared. No injectivity property of a cryptographic
function is needed, even when a child is created or a reseed wraps.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec Spec.TlsConn

variable {α β : Type} {a : Answers} {n m : Count} {g h : Rng}
  {addr : Vector UInt8 4} {now size : Nat} {priv : Bool} {bs : List UInt8}

attribute [local irreducible] Spec.Drbg.generate Spec.Drbg.reseed Spec.Drbg.instantiate
  seedSource primaryRequest instantiatePrimary instantiateSecondary secondaryRequest

private def Returns (p : OptionT HostComp α) (x : α) : Prop :=
  ∃ a n m, p.run.runFrom a n = (some x,m)

private theorem bind {p : OptionT HostComp α} {f : α → OptionT HostComp β} {y : β}
    (ok : Returns (p >>= f) y) : ∃ x, Returns p x ∧ Returns (f x) y := by
  obtain ⟨a,n,m,ok⟩ := ok
  change (p.run >>= fun r => match r with
    | some x => (f x).run
    | none => pure none).runFrom a n = _ at ok
  rw [Connect.host_bind] at ok
  cases eq : p.run.runFrom a n with
  | mk out i =>
    rw [eq] at ok
    cases out with
    | none => cases ok
    | some x => exact ⟨x,⟨a,n,i,eq⟩,a,i,m,ok⟩

private theorem pure_ret {x y : α} (ok : Returns (pure x) y) : x = y := by
  obtain ⟨_,_,_,e⟩ := ok
  exact Option.some.inj (congrArg Prod.fst e)

private theorem fail_ret {x : α} (ok : Returns failure x) : False := by
  obtain ⟨_,_,_,e⟩ := ok
  cases e

private def Children (g h : Rng) : Prop := g.pub = h.pub ∧ g.priv = h.priv

private theorem primary_request {extra : List UInt8}
    (ok : Returns (primaryRequest addr now g size extra) (bs,h)) : Children g h := by
  unfold primaryRequest at ok
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  dsimp only at ok
  split at ok
  · obtain ⟨e,_,rest⟩ := bind ok
    split at rest
    · obtain ⟨⟨_,_⟩,_,last⟩ := bind rest
      dsimp only at last
      split at last
      · cases pure_ret last; exact ⟨rfl,rfl⟩
      · exact (fail_ret last).elim
    · obtain ⟨_,bad,_⟩ := bind rest; exact (fail_ret bad).elim
  · obtain ⟨⟨_,_⟩,_,last⟩ := bind ok
    dsimp only at last
    split at last
    · cases pure_ret last; exact ⟨rfl,rfl⟩
    · exact (fail_ret last).elim

private theorem primary_setup (ok : Returns (instantiatePrimary addr now g) h) :
    Children g h := by
  unfold instantiatePrimary at ok
  split at ok
  · cases pure_ret ok; exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,rest⟩ := bind ok
    split at rest
    · cases pure_ret rest; exact ⟨rfl,rfl⟩
    · exact (fail_ret rest).elim

private theorem child_setup (ok : Returns (instantiateSecondary addr now g priv) h) :
    g = h ∨ (g.secondary priv = none ∧ (h.secondary priv).isSome = true ∧
      g.secondary (!priv) = h.secondary (!priv)) := by
  unfold instantiateSecondary at ok
  split at ok
  · exact .inl (pure_ret ok)
  · rename_i absent
    obtain ⟨i,one,rest⟩ := bind ok
    obtain ⟨⟨_,j⟩,two,last⟩ := bind rest
    dsimp only at last
    split at last
    · cases pure_ret last
      obtain ⟨p,q⟩ := primary_setup one
      obtain ⟨p',q'⟩ := primary_request two
      exact .inr ⟨absent,by cases priv <;> rfl,by cases priv; exact q.trans q'; exact p.trans p'⟩
    · exact (fail_ret last).elim

private theorem tick {σ : Type} {mech : Spec.Drbg.Mechanism σ} {x y : Spec.Drbg.Drbg σ}
    {chunk : List UInt8} (eq : Spec.Drbg.generate mech x size [] = some (chunk,y)) :
    y.reseedCounter = x.reseedCounter + 1 := by
  unfold Spec.Drbg.generate at eq
  repeat' first | split at eq | contradiction
  obtain ⟨⟨_,_⟩,_,pair⟩ := Option.map_eq_some_iff.mp eq
  cases pair
  rfl

private def Bump (d f : Spec.TlsConn.Drbg) := (f.count = d.count ∧
    f.drbg.reseedCounter = d.drbg.reseedCounter + 1) ∨ f.count = nextCount d.count

private theorem secondary (ok : Returns (secondaryRequest addr now g priv size) (bs,h)) :
    ∃ d f, g.secondary priv = some d ∧ h.secondary priv = some f ∧
      g.secondary (!priv) = h.secondary (!priv) ∧ Bump d f := by
  unfold secondaryRequest at ok
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  rename_i d hd
  split at ok
  rotate_left
  · exact (fail_ret ok).elim
  dsimp only at ok
  split at ok
  · obtain ⟨⟨e,mid⟩,req,f⟩ := bind ok
    dsimp only at f
    split at f
    rotate_left
    · obtain ⟨_,bad,_⟩ := bind f; exact (fail_ret bad).elim
    split at f
    rotate_left
    · obtain ⟨_,bad,_⟩ := bind f; exact (fail_ret bad).elim
    obtain ⟨⟨d',j⟩,p,last⟩ := bind f
    cases pure_ret p
    dsimp only at last
    split at last
    · rename_i out drbg gen
      cases pure_ret last
      obtain ⟨pub,pvt⟩ := primary_request req
      exact ⟨d,_,hd,by cases priv <;> rfl,by cases priv; exact pvt; exact pub,.inr rfl⟩
    · exact (fail_ret last).elim
  · obtain ⟨⟨d',j⟩,p,last⟩ := bind ok
    cases pure_ret p
    dsimp only at last
    split at last
    · rename_i out drbg gen
      cases pure_ret last
      exact ⟨d,{d with drbg},hd,by cases priv <;> rfl,by cases priv <;> rfl,.inl ⟨rfl,tick gen⟩⟩
    · exact (fail_ret last).elim

private def number (g : Rng) := g.pub.isSome.toNat + g.priv.isSome.toNat
private def seeds (g : Rng) :=
  (g.pub.map (·.count)).getD 0 + (g.priv.map (·.count)).getD 0
private def ticks (g : Rng) :=
  (g.pub.map (·.drbg.reseedCounter)).getD 0 + (g.priv.map (·.drbg.reseedCounter)).getD 0

/-- Count newly created children first. With both child slots fixed, track
the number of reseeds modulo the actual wrap period. In a segment without
reseed, each request increments exactly one child request counter. -/
public def Advance (g h : Rng) (k : Nat) : Prop :=
  number g < number h ∨ number g = number h ∧
    ∃ j w : Nat, j ≤ k ∧ seeds g + j = seeds h + w * 4294967295 ∧
      (j = 0 → ticks g + k = ticks h)

public theorem Advance.refl (g : Rng) : Advance g g 0 :=
  .inr ⟨rfl,0,0,by omega,by simp,by simp⟩

public theorem Advance.trans {i j : Nat} {k : Rng} (a : Advance g k i) (b : Advance k h j) :
    Advance g h (i + j) := by
  rcases a with a | ⟨a,n,r,nle,seed,tick⟩ <;>
    rcases b with b | ⟨b,m,s,mle,seed',tick'⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨a.trans b,n+m,r+s,by omega,by omega,by omega⟩

public theorem Advance.no_return {k : Nat} (a : Advance g g k) (lt : k < 4294967295) : k = 0 := by
  rcases a with a | ⟨_,n,w,le,e,t⟩ <;> omega

private theorem step {d f : Spec.TlsConn.Drbg}
    (x : g.secondary priv = some d) (y : h.secondary priv = some f)
    (z : g.secondary (!priv) = h.secondary (!priv)) (hf : Bump d f) : Advance g h 1 := by
  have e : number g = number h ∧ seeds g + f.count = seeds h + d.count ∧
      ticks g + f.drbg.reseedCounter = ticks h + d.drbg.reseedCounter := by
    cases priv <;> simp [Rng.secondary] at x y z <;>
      simp [number,seeds,ticks,x,y,z] <;> omega
  refine .inr ⟨e.1,?_⟩
  rcases hf with ⟨_,_⟩ | r
  · exact ⟨0,0,by omega,by omega,by omega⟩
  · unfold nextCount at r
    split at r
    · exact ⟨1,1,by omega,by omega,by omega⟩
    · exact ⟨1,0,by omega,by omega,by omega⟩

private theorem generate (pos : 0 < size) (lt : size < 65536)
    (ok : Returns (bytes addr now g priv size) (bs,h)) : Advance g h 1 := by
  unfold bytes at ok
  obtain ⟨k,init,run⟩ := bind ok
  have lt' : size < 2 ^ 16 := lt
  dsimp only at run
  rw [Nat.div_eq_of_lt lt', Nat.mod_eq_of_lt lt',ite_eq_right (Nat.ne_of_gt pos),
    List.replicate_zero,List.nil_append,List.foldlM_cons] at run
  obtain ⟨⟨_,j⟩,req,last⟩ := bind run
  rw [List.foldlM_nil] at last
  cases pure_ret last
  obtain ⟨⟨_,_⟩,one,two⟩ := bind req
  cases pure_ret two
  obtain ⟨d,f,x,y,z,hf⟩ := secondary one
  rcases child_setup init with rfl | ⟨absent,_,other⟩
  · exact step x y z hf
  · have same := other.trans z
    left
    cases priv <;> simp [Rng.secondary] at absent same y <;>
      simp [number,absent,same,y]

public theorem draw {source : RandomSource} {env : Env} (pos : 0 < size) (lt : size < 65536)
    (ok : (g.draw env source size).run.runFrom a n = (some (bs,h),m)) : Advance g h 1 :=
  generate (priv := source == .privateDrbg) (addr := env.primaryDrbgAddress)
    (now := env.now) (bs := bs) pos lt ⟨a,n,m,ok⟩

end TlsAuthentication.Targets.Recorder.Progress
