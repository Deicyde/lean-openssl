module

public import TlsAuthentication.Foundations.DrawSourceBudget
public import TlsAuthentication.Foundations.DrawScript
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Targets.Game
import all tls.Connection.State

/-! # The cost of each recorded request sequence at calibration

Every metered capture has an affordable route with the original host
parts. Its requests are chosen from that capture. A single adaptive
player for different captures requires a separate uniformity argument.
-/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Composition Experiment Foundations Calibration Spec.TlsConn
open Generator (volume encodeRequest route responses Test)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {ω : Ω} {a : d.Attacker} {v : Observation}
  {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

public theorem calibrated_route (env : Conditional.Environment d plan en resources)
    (hw : d.law.support ω) (within : ¬ Meter.Overrun d resources.draws a ω)
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) v last t b w) :
    ∃ rs : List Generator.Receipt,
      rs.map Generator.Receipt.event = Generator.events t ∧ rs.length ≤ 3845 ∧
      (((rs.map Generator.Receipt.move).map encodeRequest).map Oracle.Instruction.size).sum ≤
        3246885 ∧
      ∀ readout : Oracle.Instruction, 3246885 + readout.size ≤ resources.work →
        let p := route (rs.map Generator.Receipt.move) readout
        Oracle.Eligible resources.generator p ∧
        ∀ replace tape, tape.length = resources.draws →
          (Test d plan en ω p replace tape ↔ Oracle.guess (Oracle.eval readout
            (Generator.Probe.aux d plan en ω ++ responses replace tape rs))) := by
  obtain ⟨_,fee,rs,setup,_,base,record,_,room,served⟩ := captured_draws env hw within done cap
  have minimum := (receipts cap record).2.2
  change fee + (rs.length + volume rs) ≤ 65536 at room
  have few : rs.length ≤ 3845 := by omega
  have network := env.cost.size.network
  change d.limits.work + d.limits.rounds + 1 ≤ 2^40 at network
  have depth := env.cost.depth
  have width : d.limits.rounds.log2 < 40 :=
    (Nat.log2_lt (by omega : d.limits.rounds ≠ 0)).mpr (by omega)
  have price := served.price
  have factor : 5 * (d.limits.rounds.log2 + 1) + 148 ≤ 348 := by omega
  have fixed := Nat.mul_le_mul_right rs.length factor
  have cost : (((rs.map Generator.Receipt.move).map encodeRequest).map
      Oracle.Instruction.size).sum ≤ 3246885 := by omega
  refine ⟨rs,record,few,cost,?_⟩
  intro readout budget
  constructor
  · constructor
    · change ((rs.map Generator.Receipt.move).map encodeRequest).length ≤ 65536
      rw [List.length_map,List.length_map]
      omega
    · exact Nat.le_trans (Nat.add_le_add_right cost _) budget
  · intro replace tape len
    have space : volume rs ≤ tape.length := by
      change tape.length = 65536 at len
      omega
    exact served.route_test setup space rfl replace readout

end TlsAuthentication.Targets.Recorder.DrawSource
