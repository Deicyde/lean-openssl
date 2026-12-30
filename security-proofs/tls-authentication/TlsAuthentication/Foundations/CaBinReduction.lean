module

public import TlsAuthentication.Foundations.CaBinDepth

/-! # Two assignments of the original 16,384 CA tests

A length rank uses 45 tests for each of 364 positions. Alternatively
use 17 tests at each of the 921 dyadic positions. The proof of any
violation must defeat both assignments on the same independent advice.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order BitsTest
open Cut (Source rawFields Candidate Large binSlots binUpper binAt binLocator)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {r : Recorder}
  {i depth base count : Nat} {e : Advantages} {raw body : Bytes} {key : Key}


variable {L : Layout d plan q a z}

@[expose] public def Demanding (L : Layout d plan q a z) (en : Enrollment Ω)
    (e : Advantages) (count i depth base : Nat) :=
  (count : Rat) * e.authority < d.law.probability (Field L en i) ∧
  ∀ parts, Divides L en i count parts → ∃ j, j < count ∧
    e.authority < d.law.probability (fun u => Field L en i u ∧ parts j u) ∧
    Obstruction L en i (parts j) ∧
    Difficult depth base (fun u : FieldRow L en i (parts j) => ChallengeBits u)
      (bytes (L.width i) AnswerBytes)

public theorem demanding (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (high : (count : Rat) * e.authority < d.law.probability (Field L en i))
    (paid : Affordable q (L.width i) depth base) : Demanding L en e count i depth base := by
  refine ⟨high,?_⟩
  intro parts all
  obtain ⟨j,hj,mass,hard⟩ := field_part env ca high all
  exact ⟨j,hj,mass,hard,hard _ _ paid⟩

public theorem authorization_or_positions (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) ∨
    ∃ a z, Large d plan en q e a z ∧
      (∃ i, i < 364 ∧ Demanding (ranked env a z) en e 45 i (rankDepth i) (rankBudget i)) ∧
      (∃ i, i < 921 ∧
        let k := (binAt (i+8930)).1
        Demanding (shortBins env a z) en e 17 i (binDepth k) (binDepthBudget k)) := by
  rcases Cut.authorization_or_large env v hr e with done | ⟨a,z,many⟩
  · exact .inl done
  obtain ⟨i,hi,first⟩ := heavy_field env errors.2.1 many
    (show (ranked env a z).slots * 45 ≤ 16384 from (by decide : 364 * 45 ≤ 16384))
  obtain ⟨j,hj,second⟩ := heavy_field env errors.2.1 many
    (show (shortBins env a z).slots * 17 ≤ 16384 from (by decide : 921 * 17 ≤ 16384))
  exact .inr ⟨a,z,many,⟨i,hi,demanding env ca first (rank_price env.cost hi)⟩,
    j,hj,demanding env ca second (short_price env a z j)⟩

/-- The part label may depend on the complete sample. The actual
program for a part gets only the prescribed CA challenge bits. -/
@[expose] public def ByPart (L : Layout d plan q a z) (en : Enrollment Ω)
    (i count depth base : Nat) :=
  ∃ label : Ω → Fin count, ∀ j : Fin count,
    Local depth base (fun u : FieldRow L en i (fun w => label w = j) => ChallengeBits u)
      (bytes (L.width i) AnswerBytes)

public theorem ByPart.runnable (parts : ByPart L en i count depth base)
    (paid : Affordable q (L.width i) depth base) : Runnable L en i count := by
  obtain ⟨label,ready⟩ := parts
  let part := fun j u => if lt : j < count then label u = ⟨j,lt⟩ else False
  refine ⟨part,fun u _ _ => ⟨(label u).val,(label u).isLt,?_⟩,?_⟩
  · simp [part]
  intro j lt hard
  have same : part j = fun u => label u = ⟨j,lt⟩ := by funext u; simp [part,lt]
  rw [same] at hard
  have ok := hard depth base paid
  exact difficult_iff.mp ok (ready ⟨j,lt⟩).testable

/-- Either choice of layout is sufficient, separately for each
attacker and fixed tape. The cost proof is uniform in the deployment. -/
@[expose] public def Readers (env : Conditional.Environment d plan en q) :=
  ∀ a : d.Attacker, ∀ z : Advice d,
    (∀ i, i < 364 → ByPart (ranked env a z) en i 45 (rankDepth i) (rankBudget i)) ∨
    (∀ i, i < 921 →
      let k := (binAt (i+8930)).1
      ByPart (shortBins env a z) en i 17 (binDepth k) (binDepthBudget k))

public theorem authorization_readers (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (readers : Readers env) : d.game.AuthorizationBound r (budget d v plan q e) := by
  apply authorization_layout env errors ca v hr
  intro a z
  rcases readers a z with ranks | classes
  · exact ⟨ranked env a z,45,(by decide : 364 * 45 ≤ 16384),
      fun i hi => (ranks i hi).runnable (rank_price env.cost hi)⟩
  exact ⟨shortBins env a z,17,(by decide : 921 * 17 ≤ 16384),
    fun i hi => (classes i hi).runnable (short_price env a z i)⟩

end TlsAuthentication.Foundations.Authority.Machine
