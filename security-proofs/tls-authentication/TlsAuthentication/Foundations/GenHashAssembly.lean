module

public import TlsAuthentication.Cuts
public import TlsAuthentication.Foundations.CaBinReduction
public import TlsAuthentication.Foundations.SignCountGoal
public import TlsAuthentication.Foundations.GenHashAgreement

/-! # Composing the field, signing and transcript constructions

This file checks implications into the original six tasks. The four
construction inputs are explicit. They have not been proved for all
permitted deployments. The independent realization question is separate.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn
open Foundations.Generator.Machine (OmissionRead SessionRead omission_read session_read)
open Foundations.Signatures.TapeCount (winCount scale)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}

/-- A comparison of counts under the actual finite sampler. Ordinary
messages get the original overrun allowance. Only the metered portion of
the other branch is needed. The two inequalities are never added. -/
@[expose] public def SigningCounts (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) :=
  ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧
    (∀ a, d.law.probability (Signatures.Credit.FreshMessage d a false) * scale plan en ≤
      (winCount d plan en p : Rat) + worst d (Meter.Overrun d q.draws) * scale plan en) ∧
    ∀ a, d.law.probability (Signatures.Credit.Need d q a true) * scale plan en ≤
      (winCount d plan en p : Rat)

/-- The original per-seed construction is also sufficient here.
A common maximizer can collect the credit of different advice players. -/
public theorem counts_of_tapes (env : Environment d plan en q)
    (h : ∀ a z, ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ seed,
      (Signatures.TapeCount.tapes d plan en seed
        (Signatures.Cell d plan (Recorder.instrument Recorder.actual) q a z)).length ≤
      (Signatures.TapeCount.tapes d plan en seed (Signatures.Wins d plan p)).length) :
    SigningCounts d plan en q := by
  have rest := (Signatures.TapeCount.all_iff env).mpr h
  obtain ⟨p,eligible,game⟩ := Signatures.TapeCount.maximizer env
  have paid : ∀ flag a, d.law.probability (Signatures.Credit.Need d q a flag) ≤
      d.law.probability (Signatures.Wins d plan p) := by
    intro flag a
    rcases Signatures.Credit.need_or_cell env game a flag with done | ⟨z,big⟩
    · exact done
    exact (big.full.noPlayer (rest _ big.full.positive big.full.nontrivial a z
      big.full.staticCost big.full.rows)).elim
  have pos := Rat.le_of_lt (Signatures.TapeCount.scale_pos plan en)
  refine ⟨p,eligible,?_,?_⟩
  · intro a
    rw [← Signatures.TapeCount.wins_scaled env.registry env.coins,← Rat.add_mul]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans
      (Signatures.Credit.fresh_le d q a false) (Rat.add_le_add_right.mpr (paid false a))) pos
  intro a
  rw [← Signatures.TapeCount.wins_scaled env.registry env.coins]
  exact Rat.mul_le_mul_of_nonneg_right (paid true a) pos

public theorem remaining_of_reads (env : Environment d plan en q)
    (ca : Authority.Machine.Readers env)
    (counts : SigningCounts d plan en q)
    (digest : ∀ a, OmissionRead env a)
    (channel : ∀ a, SessionRead env a e) :
    Remaining d plan en v q e := by
  obtain ⟨p,ok,ordinary,other⟩ := counts
  refine ⟨origins d plan,recording d,?_,?_,?_,?_⟩
  · intro _ game errors _ hr
    exact Authority.Machine.authorization_readers env errors game v hr ca
  · intro _ game _ hr
    exact Signatures.TapeCount.signature env game v hr ⟨p,ok,ordinary⟩
  · intro _ _ gen game hash _ hr pki
    exact Signatures.Credit.transcript env pki hr
      (Signatures.TapeCount.need_le env game ⟨p,ok,other⟩)
      (omission_read env gen hash digest)
  · intro _ errors gen hash exchange schedule finished record _ hr
    exact session_read env errors gen hash exchange schedule finished record v hr channel

/-- The same implementation premise and threshold as the original goal. -/
public theorem risk_of_reads (env : Environment d plan en q)
    (games : Primitives d plan en q e) (small : (budget d v plan q e).total ≤ maxRisk)
    (ca : Authority.Machine.Readers env) (counts : SigningCounts d plan en q)
    (digest : ∀ a, OmissionRead env a) (channel : ∀ a, SessionRead env a e) :
    ∃ r : Recorder, Security d v r (budget d v plan q e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk :=
  risk_from_six (remaining_of_reads env ca counts digest channel) env games small

public theorem complete_of_reads (witness : Realizable d plan en v)
    (build : ∀ q e relay, ∀ h : Instance d plan en v q e relay,
      Authority.Machine.Readers h.environment ∧ SigningCounts d plan en q ∧
      (∀ a, OmissionRead h.environment a) ∧ (∀ a, SessionRead h.environment a e)) :
    Complete d plan en v := by
  refine ⟨witness,?_⟩
  intro q e relay h
  obtain ⟨ca,counts,digest,channel⟩ := build q e relay h
  exact full_from_six (remaining_of_reads h.environment ca counts digest channel) h

end TlsAuthentication.Conditional
