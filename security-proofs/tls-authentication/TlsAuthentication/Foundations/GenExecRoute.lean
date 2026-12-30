module

public import TlsAuthentication.Foundations.GenExecRetry
public import TlsAuthentication.Foundations.OfferPrice
import all TlsAuthentication.Foundations.CopyMove
import all TlsAuthentication.Foundations.DrawSourceHello

/-! # Paying for a fixed schedule including a possible retry

The first two batches use one- and two-bit request indices. Each
instruction has an empty second packet, so a bound specialized to that
packet pays for both batches within the original work allowance.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Recorder.Progress Spec.TlsConn Spec.Tlsext

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {cfg : Config}

@[expose] public def retryTicket (x : Request) : Receipt := ⟨2,x.1,x.2,[]⟩

@[expose] public def extended (cfg : Config) : List Receipt :=
  schedule cfg ++ (retrySchedule cfg).map retryTicket

public theorem extended_fixed (fixed : RandomizedEnrollment d en)
    (hu : d.law.support u) (hv : d.law.support v) :
    extended (d.publicInput u).cfg = extended (d.publicInput v).cfg := by
  rw [extended,extended,schedule_fixed fixed hu hv,retry_schedule_fixed fixed hu hv]

public theorem retry_extra (cfg : Config) : Recorder.DrawSource.Extra (retrySchedule cfg) := by
  unfold retrySchedule
  cases retryGroup cfg with
  | none => exact .inl rfl
  | some g => exact Recorder.DrawSource.share g

public theorem extended_size (framed : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength) :
    (extended cfg).length ≤ 431 ∧ volume (extended cfg) ≤ 13824 := by
  obtain ⟨_,_,len,size⟩ := Recorder.DrawSource.hello_limit (retry_extra cfg) framed
  rw [List.length_append] at len
  unfold extended schedule volume
  rw [List.length_append,List.length_map,List.length_map,
    List.map_append,List.map_map,List.map_map]
  rw [Recorder.DrawSource.size,List.map_append] at size
  exact ⟨len,size⟩

private theorem empty_price : (Oracle.CopyMove.round 0 0 0 []).size ≤ 35 := by
  have head := Oracle.CopyMove.literal_cost 3 0
  have arg := Oracle.CopyMove.literal_cost 0 0
  have count := Oracle.CopyMove.literal_cost 1 0
  change 3 + indicesSize (Oracle.CopyMove.literal 3 0).toList +
    indicesSize (Oracle.CopyMove.literal 0 0).toList +
    indicesSize (Oracle.CopyMove.literal 1 0).toList + 3 ≤ 35
  omega

private theorem single_price (x : Receipt) (early : x.part ≤ 2) :
    (encodeRequest x.move).size ≤ 119 + 31 * x.count := by
  have index : x.part.log2 + 1 ≤ 2 := by
    rcases (show x.part = 0 ∨ x.part = 1 ∨ x.part = 2 by omega) with h | h | h <;>
      rw [h] <;> decide
  have left := Oracle.CopyMove.round_cost x.move.tag x.part (x.part.log2 + 1)
    (List.replicate x.count 0)
  rw [List.length_replicate] at left
  exact Nat.le_trans (Nat.add_le_add left empty_price) (by omega)

private theorem price (rs : List Receipt) (early : ∀ x ∈ rs, x.part ≤ 2) :
    (((rs.map Receipt.move).map encodeRequest).map Oracle.Instruction.size).sum ≤
      119 * rs.length + 31 * volume rs := by
  induction rs with
  | nil => simp [volume]
  | cons x xs ih =>
    have one := single_price x (early x List.mem_cons_self)
    have more := ih (fun y hy => early y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons,volume,List.length_cons] at more ⊢
    omega

public theorem extended_eligible (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) {c : Oracle.Instruction} (room : c.size + 494181 ≤ q.work) :
    Oracle.Eligible q.generator (route ((extended (d.publicInput u).cfg).map Receipt.move) c) := by
  let rs := extended (d.publicInput u).cfg
  obtain ⟨len,size⟩ := extended_size (env.framing _ hu)
  have early : ∀ x ∈ rs, x.part ≤ 2 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.le_succ _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.le_refl _
  constructor
  · change ((rs.map Receipt.move).map encodeRequest).length ≤ q.draws
    rw [List.length_map,List.length_map]
    exact Nat.le_trans len (Nat.le_trans (by decide) env.cost.draws)
  · apply Nat.le_trans (Nat.add_le_add_right (price rs early) _)
    change rs.length ≤ 431 at len
    change volume rs ≤ 13824 at size
    change _ + c.size ≤ q.work
    omega

end TlsAuthentication.Foundations.Generator.Machine
