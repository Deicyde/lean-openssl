module

public import TlsAuthentication.Foundations.SignStageResidual
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # The fixed public schedule is only needed outside the directly replayed rounds -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (stack roundCode)
open Authority.Exact (atGate)
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

variable {r : Round} {src : A → Bits} {past : A → Option Bits} {first extra : Code}

open Targets.Recorder
variable {ε : Rat} {flag : Bool}

/-- The simple instructions and the calibrated component instructions
can be mixed in the same player. -/
@[expose] public def Mixed (codes : Components) (row : A → Supported d plan q a z) :=
  (∀ i r, a.val[i]? = some r → Relevant row i → ¬ Direct row i r →
    Scheduled codes (i+1) (live i ∘ row) (controls q (queriesWith codes row i))) ∧
  Scheduled codes a.val.length (live a.val.length ∘ row) (controls q (answersWith codes row)) ∧
  Scheduled codes a.val.length (live a.val.length ∘ row) (right 2048 (answersWith codes row))

private theorem stage_price (r : Round) (le : r.size ≤ Calibration.resources.endpoint) :
    stageBill Calibration.resources.endpoint r ≤
      questionBill Calibration.resources.endpoint 29 (677*2^40) := by
  have small := Nat.mul_le_mul_left 4 le
  apply Nat.le_trans (m := questionBill Calibration.resources.endpoint 5
    (4*Calibration.resources.endpoint+Calibration.resources.endpoint/4))
  · unfold stageBill stageBase questionBill measuredFront
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right small _) _) _) _
  decide +kernel

variable {row' : A → Supported d plan Calibration.resources a z}

public theorem mixed_instructions (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network) (ok : codes.Fits (2^40))
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (build : Mixed codes row') :
    (∀ i, i < a.val.length → Asked row' i
      (questionBill Calibration.resources.endpoint 29 (677*2^40))) ∧
    Answered row' (answerBill Calibration.resources.endpoint 29 (677*2^40)) := by
  have paid : Priced d.limits Calibration.resources 29 (677*2^40) := by
    rw [network]
    exact price_calibrated
  have len : a.val.length ≤ 64 :=
    Nat.le_trans a.property.1 (Nat.le_of_eq (congrArg Limits.rounds network))
  obtain ⟨head,body⟩ := measured_last env ex routes (build.2.1.wired ok len).measured
    (build.2.2.wired ok len).measured
  refine ⟨?_,measured_answer env paid head body⟩
  intro i hi
  have round := List.getElem?_eq_getElem hi
  have lift (low : Asked row' i (stageBill Calibration.resources.endpoint a.val[i])) :
      Asked row' i (questionBill Calibration.resources.endpoint 29 (677*2^40)) := by
    obtain ⟨op,charge,run⟩ := low
    exact ⟨op,Nat.le_trans charge (stage_price _ (round_room env round)),run⟩
  by_cases rel : Relevant row' i
  · by_cases direct : Direct row' i a.val[i]
    · exact lift (direct_ask env round direct)
    have ready := (build.1 i _ round rel direct).wired ok (Nat.le_trans hi len)
    exact measured_ask env paid hi (measured_queries env ex routes hi ready.measured)
  exact lift (irrelevant_ask env round rel)

public theorem need_mixed (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (Calibration.resources.limits d.limits.rounds) ε)
    (build : ∀ codes : Components, codes.Fits Calibration.resources.endpoint →
      Responds codes.exchange → RoutesAtVisits d plan codes →
      ∀ (a : d.Attacker) (z : Advice d) (xs : List (Branch d plan Calibration.resources a z flag)),
      Credit.CellExcess d plan en Calibration.resources ε a z flag →
      Minimal en ε xs → Hard (liftRow ∘ xs.get) → Mixed codes (liftRow ∘ xs.get))
    (a : d.Attacker) : d.law.probability (Credit.Need d Calibration.resources a flag) ≤ ε := by
  obtain ⟨codes,ok,ex,routes⟩ := routes_exist env
  apply measured_need env game
  intro z xs cell small hard
  have ready := build codes ok ex routes a z xs cell small hard
  exact ⟨_,_,by rw [network]; exact price_calibrated.2.2,
    mixed_instructions env network ok ex routes ready⟩

public theorem mixed_residual (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (build : 0 < ε → ε < 1 → ∀ (a : d.Attacker) (z : Advice d),
      Calibration.resources.work <
        tableWork Calibration.resources (Signatures.rows d plan (instrument actual) Calibration.resources a z).length →
      ε < ((Signatures.rows d plan (instrument actual) Calibration.resources a z).length : Rat) * keyMassLimit →
      Hard (id : Supported d plan Calibration.resources a z → _) →
      ∀ codes : Components, codes.Fits (2^40) → Responds codes.exchange →
        RoutesAtVisits d plan codes →
        Mixed codes (id : Supported d plan Calibration.resources a z → _)) :
    Residual d plan en Calibration.resources (instrument actual) ε := by
  intro pos small a z cost weight
  by_cases hard : Hard (id : Supported d plan Calibration.resources a z → _)
  · obtain ⟨codes,ok,ex,routes⟩ := routes_exist env
    obtain ⟨asks,out⟩ := mixed_instructions env network ok ex routes
      (build pos small a z cost weight hard codes ok ex routes)
    apply stage_covers (k := fun _ => questionBill Calibration.resources.endpoint 29 (677*2^40))
      env _ (fun _ _ round => asks _ (List.getElem?_eq_some_iff.mp round).choose) out
    rw [List.map_const',List.sum_replicate_nat]
    have le := Nat.le_trans a.property.1 (Nat.le_of_eq (congrArg Limits.rounds network))
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _) price_calibrated.2.2
  apply Classical.byContradiction
  intro fail
  exact hard fun _ _ cap => Classical.byContradiction fun easy => fail (covers env cap easy)

end TlsAuthentication.Foundations.Signatures.Order.Observed
