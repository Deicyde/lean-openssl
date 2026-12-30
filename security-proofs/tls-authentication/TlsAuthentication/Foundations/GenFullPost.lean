module

public import TlsAuthentication.Foundations.GenFullInitDraw
public import TlsAuthentication.Foundations.GenMeterCore
import all TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Witness.UniformRngCore
import all tls.Random
import all Drbg
import all HostComp

/-! # Space for the rest of the two ClientHello flights

When the primary was just refreshed, the child requesting it is
synchronized. The other child may need one internal request, after
which both children are synchronized. Only time, generation equality
and request counters occur in these invariants.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Targets.Recorder Targets.Recorder.Progress Spec.TlsConn
open Witness.Site
open Spec (HostComp HostOp Answers)
variable {now left n : Nat} {g h : Rng} {p d : Spec.TlsConn.Drbg}
  {priv : Bool} {addr : Vector UInt8 4} {bs : Bytes}

@[expose] public def Synced (now left : Nat) (generation : Nat) (slot : Option Drbg) :=
  ∃ d, slot = some d ∧ d.time = now ∧ d.parentCount = generation ∧
    d.drbg.reseedCounter + left ≤ 65536

public def AfterRead (now left : Nat) (g : Rng) :=
  ∃ p, g.primary = some p ∧ p.time = now ∧
    ((p.drbg.reseedCounter ≤ 2 ∧ ∃ b, Synced now left p.count (g.secondary b)) ∨
     (p.drbg.reseedCounter ≤ 3 ∧ ∀ b, Synced now left p.count (g.secondary b)))

private theorem Synced.shrink {slot : Option Drbg} {gen : Nat}
    (ok : Synced now (left+1) gen slot) : Synced now left gen slot := by
  obtain ⟨v,h,t,c,room⟩ := ok
  exact ⟨v,h,t,c,by omega⟩

private theorem Synced.current (ok : Synced now (left+1) p.count (some d)) :
    (due d secondaryInterval secondaryTimeInterval now || p.count != d.parentCount) = false := by
  obtain ⟨v,equal,time,gen,room⟩ := ok
  cases equal
  have skip : ¬ 65536 ≤ d.drbg.reseedCounter := by omega
  simp [due,secondaryInterval,secondaryTimeInterval,time,gen,skip]

private theorem AfterRead.parent (ok : AfterRead now left g) (parent : g.primary = some p) :
    due p primaryInterval primaryTimeInterval now = false := by
  obtain ⟨_,h,time,more⟩ := ok
  cases parent.symm.trans h
  have skip : ¬ 256 ≤ p.drbg.reseedCounter := by
    rcases more with ⟨le,_⟩ | ⟨le,_⟩ <;> omega
  simp [due,primaryInterval,primaryTimeInterval,time,skip]

private theorem AfterRead.advance (ok : AfterRead now (left+1) g)
    (parent : g.primary = some p) (old : g.secondary priv = some d)
    {s : Spec.Drbg.Drbg (Spec.Drbg.CtrDrbg.State alg)}
    (tick : s.reseedCounter = d.drbg.reseedCounter + 1) :
    AfterRead now left (g.setSecondary priv {d with drbg := s}) := by
  obtain ⟨_,h,time,more⟩ := ok
  cases parent.symm.trans h
  have keep (b : Bool) (aligned : Synced now (left+1) p.count (g.secondary b)) :
      Synced now left p.count ((g.setSecondary priv {d with drbg := s}).secondary b) := by
    by_cases eq : b = priv
    · subst b
      rw [old] at aligned
      obtain ⟨_,same,t,c,room⟩ := aligned
      cases same
      exact ⟨{d with drbg := s},by cases priv <;> rfl,t,c,by dsimp only; omega⟩
    have prev : (g.setSecondary priv {d with drbg := s}).secondary b = g.secondary b := by
      cases b <;> cases priv <;> first | rfl | contradiction
    rw [prev]
    exact aligned.shrink
  refine ⟨p,by cases priv <;> exact parent,time,?_⟩
  rcases more with ⟨le,b,hb⟩ | ⟨le,all⟩
  · exact .inl ⟨le,b,keep b hb⟩
  exact .inr ⟨le,fun b => keep b (all b)⟩

attribute [local irreducible] Spec.Drbg.generate Spec.Drbg.reseed Spec.Drbg.instantiate
  seedSource primaryRequest instantiatePrimary instantiateSecondary secondaryRequest

private theorem refreshed {q : Drbg} {z : Drbg}
    (short : left ≤ 2048) (parent : g.primary = some q)
    (time : q.time = now) (low : q.drbg.reseedCounter ≤ 2)
    (fresh : z.time = now) (gen : z.parentCount = q.count)
    (small : z.drbg.reseedCounter = 2) :
    AfterRead now left (g.setSecondary priv z) := by
  refine ⟨q,by cases priv <;> exact parent,time,.inl ⟨low,priv,?_⟩⟩
  exact ⟨z,by cases priv <;> rfl,fresh,gen,by omega⟩

private theorem renewed {q : Drbg} {z : Drbg}
    (short : left ≤ 2048) (ok : AfterRead now (left+1) g)
    (parent : g.primary = some p)
    (old : g.secondary priv = some d)
    (dueChild : (due d secondaryInterval secondaryTimeInterval now ||
      p.count != d.parentCount) = true)
    (time : q.time = p.time) (tick : q.drbg.reseedCounter = p.drbg.reseedCounter+1)
    (generation : q.count = p.count)
    (fresh : z.time = now) (gen : z.parentCount = q.count)
    (small : z.drbg.reseedCounter = 2) :
    AfterRead now left (({g with primary := some q} : Rng).setSecondary priv z) := by
  have different (ready : Synced now (left+1) p.count (g.secondary priv)) : False := by
    rw [old] at ready
    rw [ready.current] at dueChild
    contradiction
  obtain ⟨_,h,start,more⟩ := ok
  cases parent.symm.trans h
  rcases more with ⟨le,b,saved⟩ | ⟨_,all⟩
  · have distinct : b ≠ priv := fun same => different (same ▸ saved)
    refine ⟨q,by cases priv <;> rfl,time.trans start,.inr ⟨by omega,?_⟩⟩
    intro other
    by_cases eq : other = priv
    · subst other
      exact ⟨z,by cases priv <;> rfl,fresh,gen,by omega⟩
    have same : (({g with primary := some q} : Rng).setSecondary priv z).secondary other =
        g.secondary b := by
      cases b <;> cases priv <;> cases other <;> first | rfl | contradiction
    rw [same,generation]
    exact saved.shrink
  exact (different (all priv)).elim

end TlsAuthentication.Foundations.Generator.Machine
