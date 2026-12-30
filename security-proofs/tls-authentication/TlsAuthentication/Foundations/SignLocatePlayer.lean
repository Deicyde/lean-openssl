module

public import TlsAuthentication.Foundations.SignLocateAlign
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # Charging the directly computed answer together with every adaptive query -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

open Authority.Packet.Fragments (fee)
open Observed (Measured MeasuredHead columns restrict Resolves publicAt Priced Asked Answered)

open Authority.Machine (Components Responds)
open Observed (Scheduled Direct RoutesAtVisits questionBill answerBill stageBill)
open Targets.Recorder
variable {codes : Components} {rows : A → Supported d plan Calibration.resources a z}
  {flag : Bool} {ε : Rat}

@[expose] public def QuerySchedule (codes : Components) (row : A → Supported d plan q a z) :=
  ∀ i r, a.val[i]? = some r → Relevant row i → ¬ Direct row i r →
    Scheduled codes (i+1) (live i ∘ row) (Observed.controls q (Observed.queriesWith codes row i))

public theorem compiled_questions (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network) (ok : codes.Fits (2^40))
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (schedule : QuerySchedule codes rows) :
    ∀ i, i < a.val.length → Asked rows i
      (questionBill Calibration.resources.endpoint 29 (677*2^40)) := by
  have paid : Priced d.limits Calibration.resources 29 (677*2^40) := by
    rw [network]
    exact Observed.price_calibrated
  have len : a.val.length ≤ 64 :=
    Nat.le_trans a.property.1 (Nat.le_of_eq (congrArg Limits.rounds network))
  intro i hi
  have round := List.getElem?_eq_getElem hi
  have lift (low : Asked rows i (stageBill Calibration.resources.endpoint a.val[i])) :
      Asked rows i (questionBill Calibration.resources.endpoint 29 (677*2^40)) := by
    obtain ⟨op,charge,run⟩ := low
    exact ⟨op,Nat.le_trans charge (Observed.stage_price _ (Observed.round_room env round)),run⟩
  by_cases rel : Relevant rows i
  · by_cases direct : Direct rows i a.val[i]
    · exact lift (Observed.direct_ask env round direct)
    have ready := (schedule i _ round rel direct).wired ok (Nat.le_trans hi len)
    exact Observed.measured_ask env paid hi
      (Observed.measured_queries env ex routes hi ready.measured)
  exact lift (Observed.irrelevant_ask env round rel)

public theorem flight_covers (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network) (ok : codes.Fits (2^40))
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (schedule : QuerySchedule codes (id : Supported d plan Calibration.resources a z → _))
    (capture : Recovered (id : Supported d plan Calibration.resources a z → _)) :
    Covers d plan en Calibration.resources (instrument actual) a z := by
  have asks := compiled_questions env network ok ex routes schedule
  apply Observed.stage_covers
    (k := fun _ => questionBill Calibration.resources.endpoint 29 (677*2^40))
    env _ (fun _ _ round => asks _ (List.getElem?_eq_some_iff.mp round).choose)
    (recovered_answer env capture)
  rw [List.map_const',List.sum_replicate_nat]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ a.property.1) _)
    (calibrated_total network)

public theorem flight_need (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (Calibration.resources.limits d.limits.rounds) ε)
    (build : ∀ codes : Components, codes.Fits Calibration.resources.endpoint →
      Responds codes.exchange → RoutesAtVisits d plan codes →
      ∀ (a : d.Attacker) (z : Advice d) (xs : List (Branch d plan Calibration.resources a z flag)),
      Credit.CellExcess d plan en Calibration.resources ε a z flag →
      Minimal en ε xs → Observed.Hard (liftRow ∘ xs.get) →
        QuerySchedule codes (liftRow ∘ xs.get) ∧ Recovered (liftRow ∘ xs.get))
    (a : d.Attacker) : d.law.probability (Credit.Need d Calibration.resources a flag) ≤ ε := by
  obtain ⟨codes,ok,ex,routes⟩ := Observed.routes_exist env
  apply Observed.measured_need env game
  intro z xs cell small hard
  obtain ⟨asks,out⟩ := build codes ok ex routes a z xs cell small hard
  exact ⟨_,_,calibrated_total network,compiled_questions env network ok ex routes asks,
    recovered_answer env out⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
