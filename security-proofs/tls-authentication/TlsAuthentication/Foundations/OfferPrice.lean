module

public import TlsAuthentication.Foundations.OfferMask
public import TlsAuthentication.Foundations.DrawSourceHello
import all TlsAuthentication.Foundations.HelloDemand
import all tls.Wire
import all tls.Records.Protection

/-! # One paid query schedule for all supported enrollment seeds

A share consumes fewer draw units than its encoded entry. The initial
ClientHello framing constraint therefore suffices to pay for all the
request instructions, including their two headers, even with duplicates.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Circuit Recorder.Progress Spec.TlsConn Spec.Tlsext

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ω : Ω}

@[expose] public def ticket (x : Request) : Receipt := ⟨1,x.1,x.2,[]⟩

@[expose] public def schedule (cfg : Config) : List Receipt := (requests cfg).map ticket

public theorem schedule_size {cfg : Config}
    (framed : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength) :
    (schedule cfg).length ≤ 429 ∧ volume (schedule cfg) ≤ 13824 := by
  obtain ⟨_,len,_,price⟩ := Recorder.DrawSource.hello_limit (extra := []) (.inl rfl) framed
  rw [List.append_nil] at price
  unfold schedule volume
  rw [List.length_map,List.map_map]
  exact ⟨len,price⟩

public theorem schedule_fixed (fixed : RandomizedEnrollment d en)
    {u v : Ω} (hu : d.law.support u) (hv : d.law.support v) :
    schedule (d.publicInput u).cfg = schedule (d.publicInput v).cfg := by
  obtain ⟨profile,eq⟩ := fixed.profile
  have same : (d.publicInput u).cfg.keyShareGroups = (d.publicInput v).cfg.keyShareGroups :=
    congrArg EnrollmentProfile.keyShareGroups ((eq _ hu).trans (eq _ hv).symm)
  simp only [schedule,requests,same]

private theorem ticket_price (qs : List Request) :
    ((((qs.map ticket).map Receipt.move).map encodeRequest).map Oracle.Instruction.size).sum ≤
      153 * (qs.map ticket).length + 31 * volume (qs.map ticket) := by
  induction qs with
  | nil => simp [volume]
  | cons x xs ih =>
    have one := Oracle.CopyMove.size_le 1 (ticket x).move
    simp only [ticket,Receipt.move,List.length_replicate,List.length_nil] at one
    have price : (encodeRequest (ticket x).move).size ≤ 153 + 31 * x.2 := by
      change (encodeRequest (ticket x).move).size ≤ 5 * 1 + 31 * (x.2 + 0) + 148 at one
      omega
    simp only [List.map_cons,List.sum_cons,volume,List.length_cons] at ih ⊢
    change _ ≤ 153 * _ + 31 * (x.2 + _)
    omega

public theorem schedule_eligible (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) {c : Oracle.Instruction} (room : c.size + 494181 ≤ q.work) :
    Oracle.Eligible q.generator (route ((schedule (d.publicInput ω).cfg).map Receipt.move) c) := by
  let rs := schedule (d.publicInput ω).cfg
  obtain ⟨len,size⟩ := schedule_size (env.framing _ hw)
  have price : (((rs.map Receipt.move).map encodeRequest).map Oracle.Instruction.size).sum ≤
      153 * rs.length + 31 * volume rs := ticket_price _
  constructor
  · change ((rs.map Receipt.move).map encodeRequest).length ≤ q.draws
    rw [List.length_map,List.length_map]
    exact Nat.le_trans len (Nat.le_trans (by decide) env.cost.draws)
  · apply Nat.le_trans (Nat.add_le_add_right price _)
    change rs.length ≤ 429 at len
    change volume rs ≤ 13824 at size
    change _ + c.size ≤ q.work
    omega

public theorem schedule_moves {cfg : Config} {xs : List Reply}
    (demand : xs.map Prod.fst = requests cfg) :
    (offerRow 1 xs).map Receipt.move = (schedule cfg).map Receipt.move := by
  rw [schedule,← demand,offerRow,List.map_map,List.map_map,List.map_map]
  rfl

end TlsAuthentication.Foundations.Generator
