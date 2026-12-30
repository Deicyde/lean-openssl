module

public import TlsAuthentication.Foundations.SessionAttemptsOnline
public import TlsAuthentication.Foundations.Projection
import all TlsAuthentication.Foundations.SessionAttemptsOutput
import all TlsAuthentication.Foundations.SessionAttemptsFlight
import all TlsAuthentication.Foundations.OriginsSlots
import all TlsAuthentication.Foundations.Projection
import all TlsAuthentication.Targets.Game
import all tls.Wire

/-!
# Comparing two adaptive streams in chronological order

The slot's last nonempty reply could occur before or after the critical
BIO write. Detect the first protected reply from the wire instead. A
service transition that produces one consumes that slot, so a second
such reply cannot follow.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Service

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {s : S} {h : History} {id i : Nat} {peer : ServerSend} {b : Wire}
  {packet reply : Bytes} {next : S} {l : Limits} {p : Nat × Bytes}

@[expose] public def responseLedger (reply : Bytes) : Ledger :=
  scanPackets (reply.length / 5) 0 reply

/-- Chronological ledgers. Drop a retry reply with no protected packets. -/
@[expose] public def ledgers (id : Nat) (h : History) : List Ledger :=
  (responses id h).flatMap fun r => if responseLedger r = [] then [] else [responseLedger r]

private theorem ledger_append (id : Nat) (left right : History) :
    ledgers id (left ++ right) = ledgers id left ++ ledgers id right := by
  rw [ledgers,response_append,List.flatMap_append]
  rfl

private theorem clear_empty {raw msgs : Bytes} (ok : ClearRecords raw msgs) :
    responseLedger raw = [] := by
  obtain ⟨n,_,read⟩ := scan_clear (seq := 0) (fuel := raw.length / 5) ok []
    (by rw [List.append_nil]; exact Nat.le_refl _)
  rw [List.append_nil] at read
  unfold responseLedger
  rw [read]
  cases n <;> rfl

private theorem slot_step
    (step : plan.Step srv s i packet next reply h) :
    ledgers id (h ++ [.output i reply]) = [] ∨
      (plan.slot next id).consumed = true ∧ (ledgers id (h ++ [.output i reply])).length ≤ 1 := by
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1,action.1]
      left; simp [ledgers,responses]
    · rw [action.2.1,action.1]
      left; simp [ledgers,responses]
    · obtain ⟨retry,rfl,rfl,_⟩ := action
      have empty := clear_empty (Origins.clear_record _ retry.2.2.1)
      left
      by_cases same : i = id
      · simp [ledgers,responses,same]
        exact fun _ => empty
      · simp [ledgers,responses,same]
    obtain ⟨consumed,_,_,_,_,_,exchange⟩ := action
    split at exchange
    · rw [exchange.2,exchange.1]
      left; simp [ledgers,responses]
    split at exchange
    · rw [exchange.2,exchange.1]
      left; simp [ledgers,responses]
    obtain ⟨_,_,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2,signed.1]
      left; simp [ledgers,responses]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,log⟩ := signed
    rw [log]
    by_cases same : i = id
    · subst i
      right
      refine ⟨by rw [consumed],?_⟩
      by_cases zero : reply = [] <;> by_cases none : responseLedger reply = [] <;>
        simp [ledgers,responses,zero,none]
    · left
      simp [ledgers,responses,same]
  · obtain ⟨rfl,rfl,rfl⟩ := step
    left
    simp [ledgers,responses]

public theorem one_ledger (honest : HonestServer g plan) (id : Nat) (program : Script) (s : S)
    (log : List (Call × Result)) :
    (ledgers id (history g.server program s log)).length ≤ 1 := by
  induction program generalizing s log with
  | stop => exact Nat.zero_le _
  | client cmd next ih =>
    cases log with
    | nil => exact Nat.zero_le _
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history]
      split
      · exact Nat.zero_le _
      split
      · exact Nat.zero_le _
      · exact ih r s tail
  | corrupt key next ih =>
    exact ih ((g.server.credential s key).getD []) s log
  | server i packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s i packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    rw [history,received]
    change (ledgers id (entries ++ [.output i reply] ++ history g.server (next reply) s' log)).length ≤ 1
    rw [ledger_append]
    rcases slot_step (id := id) (honest.transition _ _ _ _ _ _ received) with clear | ⟨spent,le⟩
    · rw [clear,List.nil_append]; exact ih reply s' log
    have empty : ledgers id (history g.server (next reply) s' log) = [] := by
      rw [ledgers,spent_silent honest _ _ _ spent]
      rfl
    rwa [empty,List.append_nil]

private theorem sole_ledger (limit : (ledgers id h).length ≤ 1)
    (nonempty : outgoing id h ≠ []) : ledgers id h = [outgoing id h] := by
  unfold ledgers at limit ⊢
  change responseLedger ((responses id h).getLast?.getD []) ≠ [] at nonempty
  change _ = [responseLedger ((responses id h).getLast?.getD [])]
  generalize responses id h = replies at limit nonempty ⊢
  let xs := replies.reverse
  have rev : replies = xs.reverse := (List.reverse_reverse _).symm
  rw [rev] at limit nonempty ⊢
  clear_value xs
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons x xs =>
    rw [List.reverse_cons] at limit nonempty ⊢
    simp only [List.getLast?_concat,Option.getD_some] at nonempty ⊢
    rw [List.flatMap_append,List.flatMap_singleton,ite_eq_right nonempty] at limit ⊢
    rw [List.length_append,List.length_singleton] at limit
    have : ∀ xs : List Ledger, xs.length + 1 ≤ 1 → xs = [] :=
      fun xs h => List.length_eq_zero_iff.mp (by omega)
    rw [this _ limit,List.nil_append]

/-- Wait until both streams are available. A replayed packet or an
incomplete frame produces no terminal result. -/
@[expose] public def decision (l : Limits) (id : Nat) (h : History) : Option (Nat × Bytes) :=
  match (ledgers id h).head? with
  | none => none
  | some sent => probe l sent (clientLog h)

/-- Once a packet is determined, even an arbitrary suffix containing
more traffic in this slot cannot change the selection. -/
public theorem decision_append (found : decision l id h = some p) (later : History) :
    decision l id (h ++ later) = some p := by
  unfold decision at found ⊢
  rw [ledger_append,client_append]
  cases eq : ledgers id h with
  | nil => rw [eq] at found; contradiction
  | cons tx more =>
    rw [eq] at found
    exact probe_append found _

public theorem decision_of_probe {a : A} {ω : Ω} {v : Observation}
    (honest : HonestServer g plan) (hw : g.law.support ω)
    (done : Composition.execute (spec g.address) (g.sample a ω).input = .done v)
    (nonempty : outgoing id (g.log a ω v) ≠ [])
    (found : probe l (outgoing id (g.log a ω v)) v.log = some p) :
    decision l id (g.log a ω v) = some p := by
  have limit : (ledgers id (g.log a ω v)).length ≤ 1 :=
    one_ledger honest id (g.script a ω) (g.initial ω) v.log
  unfold decision
  rw [sole_ledger limit nonempty,(honest.projection a ω v hw done).1]
  exact found

end TlsAuthentication.Foundations.Origins.SessionCut
