module

public import TlsAuthentication.Foundations.SignLocateWork
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # Applying the handshake reader to both uses of the signing game -/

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
open Observed (RoutesAtVisits Hard)
open Targets.Recorder
variable {ε : Rat} {flag : Bool} {codes : Components}

public theorem located_residual (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (build : 0 < ε → ε < 1 → ∀ (a : d.Attacker) (z : Advice d),
      Calibration.resources.work <
        tableWork Calibration.resources (Signatures.rows d plan (instrument actual) Calibration.resources a z).length →
      ε < ((Signatures.rows d plan (instrument actual) Calibration.resources a z).length : Rat) * keyMassLimit →
      Hard (id : Supported d plan Calibration.resources a z → _) →
      ∀ codes : Components, codes.Fits (2^40) → Responds codes.exchange →
        RoutesAtVisits d plan codes →
        QuerySchedule codes (id : Supported d plan Calibration.resources a z → _) ∧
          Decode (id : Supported d plan Calibration.resources a z → _)) :
    Residual d plan en Calibration.resources (instrument actual) ε := by
  intro pos small a z cost mass
  by_cases hard : Hard (id : Supported d plan Calibration.resources a z → _)
  · obtain ⟨codes,ok,ex,routes⟩ := Observed.routes_exist env
    obtain ⟨schedule,answer⟩ := build pos small a z cost mass hard codes ok ex routes
    exact flight_covers env network ok ex routes schedule (answer.recovered env)
  apply Classical.byContradiction
  intro fail
  exact hard fun _ _ cap => Classical.byContradiction fun easy =>
    fail (Observed.covers env cap easy)

@[expose] public def Readable (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (ε : Rat) (flag : Bool) :=
  ∀ codes : Components, codes.Fits Calibration.resources.endpoint →
    Responds codes.exchange → RoutesAtVisits d plan codes →
    ∀ (a : d.Attacker) (z : Advice d) (xs : List (Branch d plan Calibration.resources a z flag)),
    Credit.CellExcess d plan en Calibration.resources ε a z flag →
    Minimal en ε xs → Hard (liftRow ∘ xs.get) →
    QuerySchedule codes (liftRow ∘ xs.get) ∧ Decode (liftRow ∘ xs.get)

public theorem need_from_flight (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (Calibration.resources.limits d.limits.rounds) ε)
    (ready : Readable d plan en ε flag) (a : d.Attacker) :
    d.law.probability (Credit.Need d Calibration.resources a flag) ≤ ε := by
  apply flight_need env network game _ a
  intro codes ok ex routes a z xs cell small hard
  obtain ⟨asks,answer⟩ := ready codes ok ex routes a z xs cell small hard
  exact ⟨asks,answer.recovered env⟩

/-- For a family on which the signing bound fails, the failure is
uniform over the permitted public component choices. -/
public theorem flight_obstruction (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (Calibration.resources.limits d.limits.rounds) ε)
    (a : d.Attacker)
    (high : ε < d.law.probability (Credit.Need d Calibration.resources a flag)) :
    ∃ (z : Advice d) (xs : List (Branch d plan Calibration.resources a z flag)),
      Credit.CellExcess d plan en Calibration.resources ε a z flag ∧
      Minimal en ε xs ∧ Hard (liftRow ∘ xs.get) ∧
      ∀ codes : Components, codes.Fits (2^40) → Responds codes.exchange →
        RoutesAtVisits d plan codes → QuerySchedule codes (liftRow ∘ xs.get) →
        ¬ Decode (liftRow ∘ xs.get) := by
  obtain ⟨z,xs,cell,small,hard⟩ := (Observed.need_or_conflict env game a flag).resolve_left
    (Rat.not_le.mpr high)
  refine ⟨z,xs,cell,small,hard,?_⟩
  intro codes ok ex routes steps available
  have asks := compiled_questions env network ok ex routes steps
  have out := recovered_answer env (available.recovered env)
  exact Rat.not_le.mpr small.1
    (Observed.measured_mass env game (calibrated_total network) asks out)

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
