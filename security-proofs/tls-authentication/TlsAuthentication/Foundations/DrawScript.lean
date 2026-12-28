module

public import TlsAuthentication.Foundations.DrawReal
import all tls.Random
import all HostComp

/-!
# A charged player for all samples with a common request sequence

Only source, API part, and requested length are compiled. The readout
is a circuit on the auxiliary input and the encoded public responses.
All request instructions are paid for, including repeated requests.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Circuit

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω}
  {g last : Spec.TlsConn.Rng} {part used : Nat} {rs : List Receipt}

@[expose] public def encodeRequest (m : Oracle.Move) : Oracle.Instruction :=
  Oracle.CopyMove.instruction (m.index.log2 + 1) m

@[expose] public def route (ms : List Oracle.Move) (readout : Oracle.Instruction) :
    Oracle.Player := ⟨ms.map encodeRequest,readout⟩

@[expose] public def responses (replace : Bool) (tape : Bytes) : List Receipt → Bits
  | [] => []
  | x :: xs => answer x replace tape ++ responses replace (tape.drop x.count) xs

public theorem ask_eval (x : Receipt) (past : Bits) :
    Oracle.eval (encodeRequest x.move) past = x.move := by
  apply Oracle.CopyMove.eval
  · simp only [Receipt.move]; split <;> decide
  · by_cases z : x.move.index = 0
    · rw [z]; decide
    exact (Nat.log2_lt z).mp (Nat.lt_succ_self _)

public theorem route_emits (rs : List Receipt) (replace : Bool) (tape : Bytes) (past : Bits) :
    Emits replace tape past ((rs.map Receipt.move).map encodeRequest) rs
      (past ++ responses replace tape rs) := by
  induction rs generalizing tape past with
  | nil => rw [responses,List.append_nil]; exact .nil
  | cons x xs ih =>
    rw [responses,← List.append_assoc]
    exact .cons (ask_eval x past) (ih _ _)

public theorem Served.route_test {plan : ServicePlan S} {en : Enrollment Ω}
    {ms : List Oracle.Move} {tape : Bytes}
    (ok : Served d ω g 0 0 rs last)
    (setup : (Spec.TlsConn.Rng.setup ⟨d.address,(d.publicInput ω).epoch⟩
      (d.publicInput ω).cfg).run.run (d.host ω 0) = .done g)
    (space : volume rs ≤ tape.length) (layout : rs.map Receipt.move = ms)
    (replace : Bool) (readout : Oracle.Instruction) :
    Test d plan en ω (route ms readout) replace tape ↔
      Oracle.guess (Oracle.eval readout
        (Probe.aux d plan en ω ++ responses replace tape rs)) := by
  subst ms
  exact ok.test (player := route _ readout) setup space (route_emits _ _ _ _)

public theorem Served.price (ok : Served d ω g part used rs last) :
    (((rs.map Receipt.move).map encodeRequest).map Oracle.Instruction.size).sum ≤
      (5 * (d.limits.rounds.log2 + 1) + 148) * rs.length + 31 * volume rs := by
  induction ok with
  | nil => simp [volume]
  | @ask g next last part used x xs m pos _ limit _ _ _ ih =>
    have size := Oracle.CopyMove.size_le (x.move.index.log2 + 1) x.move
    change (encodeRequest x.move).size ≤ _ at size
    simp only [Receipt.move,List.length_replicate,List.length_nil] at size
    change (encodeRequest x.move).size ≤ 5 * (x.part.log2 + 1) + 31 * (x.count + 0) + 148 at size
    have width : x.part.log2 ≤ d.limits.rounds.log2 :=
      (Nat.le_log2 (by omega : d.limits.rounds ≠ 0)).mpr
        (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt pos)) limit)
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.length_cons,
      Nat.mul_succ,show volume (x :: xs) = x.count + volume xs from rfl]
    omega

public theorem Served.eligible {q : Resources} {ms : List Oracle.Move}
    {readout : Oracle.Instruction} (ok : Served d ω g part used rs last)
    (layout : rs.map Receipt.move = ms) (meter : 116 + (rs.length + volume rs) ≤ q.draws)
    (room : (5 * (d.limits.rounds.log2 + 1) + 148) * rs.length + 31 * volume rs +
      readout.size ≤ q.work) :
    Oracle.Eligible q.generator (route ms readout) := by
  subst ms
  constructor
  · change ((rs.map Receipt.move).map encodeRequest).length ≤ q.draws
    rw [List.length_map,List.length_map]
    omega
  · exact Nat.le_trans (Nat.add_le_add_right ok.price _) room

end TlsAuthentication.Foundations.Generator
