module

public import TlsAuthentication.Foundations.CaBinAnswer
public import TlsAuthentication.Foundations.CaBinPrice
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SessionUnion

/-! # The cost of one certificate position

Pay only for the width of this position. The bit functions are those of
the replay and raw field reader, including the header of the final answer.
The circuit needs to give the right answer only on the indicated part of
the winning challenges. Membership itself requires no program.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order BitsTest
open Cut (Source rawFields Candidate Large binSlots binUpper binAt binLocator)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {r : Recorder}
  {i depth base count : Nat} {e : Advantages} {raw body : Bytes} {key : Key}

variable {L : Layout d plan q a z} {P : Ω → Prop}

public abbrev FieldRow (L : Layout d plan q a z) (en : Enrollment Ω)
    (i : Nat) (P : Ω → Prop) :=
  {u : Ω // d.law.support u ∧ Field L en i u ∧ P u}

@[expose] public def ChallengeBits (u : FieldRow L en i P) :=
  authorityInput d.game en.book u.val

@[expose] public def AnswerBytes (u : FieldRow L en i P) :=
  L.recover en.signWidth i (ChallengeBits u)

@[expose] public def Obstruction (L : Layout d plan q a z) (en : Enrollment Ω)
    (i : Nat) (P : Ω → Prop) :=
  ∀ depth base, Affordable q (L.width i) depth base →
    Difficult depth base (fun u : FieldRow L en i P => ChallengeBits u)
      (bytes (L.width i) AnswerBytes)

public theorem raw_player (env : Conditional.Environment d plan en q)
    (ok : ¬ Obstruction L en i P) :
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
      ∀ u, d.law.support u → Field L en i u → P u → Cut.Wins d en player u := by
  have possible : ∃ depth base, Affordable q (L.width i) depth base ∧
      Testable depth base (fun u : FieldRow L en i P => ChallengeBits u)
        (bytes (L.width i) AnswerBytes) := by
    apply Classical.byContradiction
    intro no
    exact ok fun j k paid => difficult_iff.mpr fun easy => no ⟨j,k,paid,easy⟩
  obtain ⟨_,_,paid,easy⟩ := possible
  have inputs (u : FieldRow L en i P) : (ChallengeBits u).length ≤ q.endpoint :=
    Nat.le_trans (Nat.le_add_right _ _) (env.cost.size.material u.val u.property.1)
  have lengths (u : FieldRow L en i P) : (AnswerBytes u).length ≤ L.width i :=
    u.property.2.1.2
  obtain ⟨op,fee,right⟩ := build_answer env paid
    (Nat.le_trans (L.short i) (by decide)) inputs lengths easy
  refine ⟨⟨[],op⟩,⟨Nat.le_refl _,by change 0 + op.size ≤ q.work; rwa [Nat.zero_add]⟩,?_⟩
  intro u hu field inside
  let row : FieldRow L en i P := ⟨u,hu,field,inside⟩
  change (en.book u).Forgery (Oracle.eval op (ChallengeBits row)).left
  rw [right]
  exact field.1.win env hu

public theorem raw_part (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (ok : ¬ Obstruction L en i P) :
    d.law.probability (fun u => Field L en i u ∧ P u) ≤ e.authority := by
  obtain ⟨p,eligible,works⟩ := raw_player env ok
  exact Rat.le_trans (Origins.event_le d.law (fun u hu h => works u hu h.1 h.2)) (ca p eligible)

public theorem width_obstruction (env : Conditional.Environment d plan en q)
    (h : Obstruction L en i P) :
    Difficult 4 (binBudget (L.width i)) (fun u : FieldRow L en i P => ChallengeBits u)
      (bytes (L.width i) AnswerBytes) :=
  h _ _ (bin_price env.cost (L.short i))

end TlsAuthentication.Foundations.Authority.Machine
