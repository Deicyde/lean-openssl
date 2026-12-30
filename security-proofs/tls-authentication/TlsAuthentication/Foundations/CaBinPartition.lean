module

public import TlsAuthentication.Foundations.CaBinMass
import all TlsAuthentication.Foundations.SessionUnion

/-! # Concentration on a single public CA field

The choices of the position and the part within a position may depend
on the entire run. Each program must work on a whole part. Overlapping
parts are allowed and the assignment is never given to the player.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order BitsTest
open Cut (Source rawFields Candidate Large binSlots binUpper binAt binLocator)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {r : Recorder}
  {i depth base count : Nat} {e : Advantages} {raw body : Bytes} {key : Key}

variable {L : Layout d plan q a z}

@[expose] public def Divides (L : Layout d plan q a z) (en : Enrollment Ω)
    (i count : Nat) (parts : Nat → Ω → Prop) :=
  ∀ u, d.law.support u → Field L en i u → ∃ j, j < count ∧ parts j u

/-- The position's mass forces at least one part to exceed the game
allowance under every proposed assignment. -/
public theorem field_part (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (mass : (count : Rat) * e.authority < d.law.probability (Field L en i))
    {parts : Nat → Ω → Prop} (all : Divides L en i count parts) :
    ∃ j, j < count ∧ e.authority < d.law.probability (fun u => Field L en i u ∧ parts j u) ∧
      Obstruction L en i (parts j) := by
  apply Classical.byContradiction
  intro no
  apply Rat.not_le.mpr mass
  refine Rat.le_trans (Origins.event_le _ ?_) (d.law.union_bound count
    (fun j u => Field L en i u ∧ parts j u) e.authority ?_)
  · intro u hu field
    obtain ⟨j,lt,inside⟩ := all u hu field
    exact ⟨j,lt,field,inside⟩
  intro j hj
  apply Classical.byContradiction
  intro over
  exact over (raw_part (e := e) env ca (fun h => no ⟨j,hj,Rat.not_le.mp over,h⟩))

public theorem heavy_field (env : Conditional.Environment d plan en q)
    (pos : 0 ≤ e.authority) (large : Large d plan en q e a z)
    (room : L.slots * count ≤ 16384) :
    ∃ i, i < L.slots ∧
      (count : Rat) * e.authority < d.law.probability (Field L en i) := by
  have price : (L.slots : Rat) * ((count : Rat) * e.authority) ≤ e.issuance := by
    rw [← Rat.mul_assoc,← Rat.natCast_mul]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr room) pos
  apply Classical.byContradiction
  intro no
  apply Rat.not_le.mpr large
  refine Rat.le_trans (Origins.event_le _ ?_) (Rat.le_trans
    (d.law.union_bound L.slots (Field L en) _ ?_) price)
  · rintro u _ ⟨raw,hit⟩
    exact located L env hit
  intro i hi
  exact Rat.not_lt.mp fun over => no ⟨i,hi,over⟩

@[expose] public def Runnable (L : Layout d plan q a z) (en : Enrollment Ω)
    (i count : Nat) :=
  ∃ parts, Divides L en i count parts ∧
    ∀ j, j < count → ¬ Obstruction L en i (parts j)

public theorem field_small (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (ready : Runnable L en i count) :
    d.law.probability (Field L en i) ≤ (count : Rat) * e.authority := by
  obtain ⟨parts,all,play⟩ := ready
  apply Rat.not_lt.mp
  intro mass
  obtain ⟨j,lt,_,hard⟩ := field_part env ca mass all
  exact play j lt hard

/-- An implication to the original authorization goal at its original price. -/
public theorem authorization_layout (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (build : ∀ a z, ∃ (L : Layout d plan q a z) (count : Nat), L.slots * count ≤ 16384 ∧
      ∀ i, i < L.slots → Runnable L en i count) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  rcases Cut.authorization_or_large env v hr e with done | ⟨a,z,many⟩
  · exact done
  obtain ⟨L,n,room,ready⟩ := build a z
  obtain ⟨i,hi,over⟩ := heavy_field (L := L) env errors.2.1 many room
  exact (Rat.not_le.mpr over (field_small env ca (ready i hi))).elim

end TlsAuthentication.Foundations.Authority.Machine
