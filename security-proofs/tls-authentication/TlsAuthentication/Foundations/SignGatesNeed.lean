module

public import TlsAuthentication.Foundations.SignGatesCompile
public import TlsAuthentication.Foundations.SignGatesPrice
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # From measured wire computations to the original signing games -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}


@[expose] public def ComputableFields (codes : Components) (row : A → Supported d plan q a z)
    (depth base : Nat) : Prop :=
  (∀ i, i < a.val.length → Relevant row i →
    Measured (live i ∘ row) (controls q (queriesWith codes row i)) depth base) ∧
  Measured (live a.val.length ∘ row) (controls q (answersWith codes row)) depth base ∧
  Measured (live a.val.length ∘ row) (right 2048 (answersWith codes row)) depth base

public theorem priced_instructions (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (paid : Priced d.limits q depth base) (cols : ComputableFields codes row depth base) :
    (∀ i, i < a.val.length → Asked row i (questionBill q.endpoint depth base)) ∧
    Answered row (answerBill q.endpoint depth base) := by
  obtain ⟨head,body⟩ := measured_last env ex routes cols.2.1 cols.2.2
  refine ⟨?_,measured_answer env paid head body⟩
  intro i hi
  by_cases use : Relevant row i
  · exact measured_ask env paid hi (measured_queries env ex routes hi (cols.1 i hi use))
  obtain ⟨op,short,run⟩ := idle_ask_exact env hi use
  have low : 52 ≤ bill q.endpoint 0 3 := by unfold bill; omega
  exact ⟨op,Nat.le_trans short (Nat.le_trans low (Nat.le_add_left _ _)),run⟩

open Authority.Machine (Fragment callCount extraCost assembleCalls)

/-- A fixed list of gates and invocations for one instruction half.
The last decisions may use different bits of the computed registers. -/
@[expose] public def WiredFields (src : A → Bits) (cols : List (Bit A)) :=
  ∃ steps : List Fragment, (∀ f ∈ steps, pricedFragment f) ∧
    callCount steps ≤ 192 ∧ extraCost steps ≤ 100*2^40 ∧
    Simple (fun u => gates (src u) (assembleCalls steps)) cols 29

public theorem WiredFields.measured {src : A → Bits} {cols : List (Bit A)}
    (ready : WiredFields src cols) : Measured src cols 29 (677*2^40) := by
  obtain ⟨steps,valid,calls,extra,read⟩ := ready
  exact ⟨_,calls_calibrated valid calls extra,read⟩

@[expose] public def Wiring (codes : Components) (row : A → Supported d plan q a z) :=
  (∀ i, i < a.val.length → Relevant row i →
    WiredFields (live i ∘ row) (controls q (queriesWith codes row i))) ∧
  WiredFields (live a.val.length ∘ row) (controls q (answersWith codes row)) ∧
  WiredFields (live a.val.length ∘ row) (right 2048 (answersWith codes row))

public theorem Wiring.paid {row : A → Supported d plan Calibration.resources a z}
    (network : d.limits = Calibration.network)
    (ready : Wiring codes row) :
    ∃ depth base, Priced d.limits Calibration.resources depth base ∧
      ComputableFields codes row depth base :=
  ⟨29,677*2^40,by rw [network]; exact price_calibrated,
    fun i hi yes => (ready.1 i hi yes).measured,ready.2.1.measured,ready.2.2.measured⟩

variable {ε : Rat} {flag : Bool}

@[expose] public def QuestionsFit (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (ε : Rat) (flag : Bool) (codes : Components) :=
  ∀ (a : d.Attacker) (z : Advice d) (xs : List (Branch d plan q a z flag)),
    Credit.CellExcess d plan en q ε a z flag → Minimal en ε xs → Hard (liftRow ∘ xs.get) →
    ∃ depth base, Priced d.limits q depth base ∧ ComputableFields codes (liftRow ∘ xs.get) depth base

public theorem need_components (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (fit : QuestionsFit d plan en q ε flag codes) (a : d.Attacker) :
    d.law.probability (Credit.Need d q a flag) ≤ ε := by
  apply measured_need env game
  intro z xs cell small hard
  obtain ⟨_,_,paid,ready⟩ := fit a z xs cell small hard
  exact ⟨_,_,paid.2.2,priced_instructions env ex routes paid ready⟩

public theorem need_wired (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (Calibration.resources.limits d.limits.rounds) ε)
    (build : ∀ codes : Components, codes.Fits Calibration.resources.endpoint →
      Responds codes.exchange → RoutesAtVisits d plan codes →
      ∀ (a : d.Attacker) (z : Advice d) (xs : List (Branch d plan Calibration.resources a z flag)),
      Credit.CellExcess d plan en Calibration.resources ε a z flag →
      Minimal en ε xs → Hard (liftRow ∘ xs.get) → Wiring codes (liftRow ∘ xs.get))
    (a : d.Attacker) : d.law.probability (Credit.Need d Calibration.resources a flag) ≤ ε := by
  obtain ⟨codes,ok,ex,routes⟩ := routes_exist env
  apply need_components env game ex routes _ a
  intro a z xs cell small hard
  exact (build codes ok ex routes a z xs cell small hard).paid network

end TlsAuthentication.Foundations.Signatures.Order.Observed
