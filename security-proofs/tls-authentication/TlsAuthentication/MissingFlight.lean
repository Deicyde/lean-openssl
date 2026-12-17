module

public import TlsAuthentication.Api
public import TlsAuthentication.Continuation
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# No missing flight at the first successful connect

Run the original setup and step semantics, restricted to the commands of the existing
experiment. The witness comes from the suspended program, the actual received messages
and the actual final key changes. No distributional assumption is used to obtain it.
-/

namespace TlsAuthentication
open Spec.TlsConn Composition

namespace Bridge
open Connect Experiment

variable {address : Vector UInt8 4} {cfg : Config}

public theorem setup_good {answers : Spec.Answers} {s : State}
    (h : (setup address cfg).run.run answers = .done s) : Good cfg s := by
  have run : Ends (setup address cfg) s := ⟨answers, fun _ => 0, h⟩
  unfold setup at run
  obtain ⟨_, _, run⟩ := split_bind run
  obtain ⟨_, _, run⟩ := split_bind run
  obtain rfl := pure_end run
  exact ⟨rfl, rfl, (fun _ eq => by cases eq), (fun eq => by cases eq)⟩

/-- Derive the command restriction from the schedule, rather than postulating that
the application refrained from making data or shutdown calls. -/
public theorem schedule_calls {p : Schedule} {past : List ServerSend} {world : World}
    {log : List (Call × Result)} (b : Branch (p.plan past) log world) :
    ∀ q ∈ log.map Prod.fst, ∃ cmd : Command, q = cmd.call := by
  induction p generalizing past log world with
  | stop =>
    rw [Schedule.plan] at b
    cases b
    simp
  | issue prior cmd next ih =>
    rw [Schedule.plan] at b
    cases b with
    | @ask _ _ r rest _ tail =>
      intro q mem
      rcases List.mem_cons.mp mem with eq | later
      · exact ⟨cmd, eq⟩
      · dsimp only at tail
        split at tail
        · cases tail; cases later
        · exact ih r tail q later

/-- All results are admitted during the induction, including failed calls and
nonblocking retries. A terminal failure cannot later produce a connected state. -/
public theorem plays_safe {host : Spec.Host} {k : Nat}
    {start last : (spec address).State} {qs : List Call} {rs : List Result}
    (steps : Plays (spec address) host k start qs rs last)
    (allowed : ∀ q ∈ qs, ∃ cmd : Command, q = cmd.call) (hs : Safe cfg start) :
    Safe cfg last := by
  induction qs generalizing k start rs with
  | nil => cases steps; exact hs
  | cons q qs ih =>
    obtain ⟨cmd, rfl⟩ := allowed q List.mem_cons_self
    cases steps with
    | cons first rest =>
      have mid := safe_step (address := address) (answers := host (k + 1))
        continue_good cmd hs first
      exact ih rest (fun c hc => allowed c (List.mem_cons_of_mem _ hc)) mid

end Bridge

namespace Experiment
open Bridge

variable {address : Vector UInt8 4} {x : Sample} {v : Observation} {last : State}
  {Ω : Type}

/-- Pointwise driver theorem. Freshness, peer sends, authorization, key generation
distributions and implementation equivalence are not premises. -/
public theorem ReferenceEnd.evidence
    (branch : Branch x.input.plan v.log v.world)
    (reached : ReferenceEnd address x v last) (connected : last.stage = .connected) :
    ∃ w, Evidence x.config last w := by
  obtain ⟨_, init, steps, _⟩ := reached
  have commands := schedule_calls (p := x.schedule) (past := []) branch
  rcases plays_safe steps commands (.inr (setup_good init)) with failed | live
  · rw [connected] at failed
    cases failed
  · exact (live.connected connected).2

/-- A successful observed connect of the reference client suffices to obtain the
same checked flight, reported key and installed secrets in its reference state. -/
public theorem accepted_evidence {sent : List ServerSend}
    (run : Composition.execute (spec address) x.input = .done v)
    (success : v.world = some sent) :
    ∃ last w, ReferenceEnd address x v last ∧ last.stage = .connected ∧
      Evidence x.config last w := by
  obtain ⟨last, reached, _, connected, _⟩ := spec_acceptance run success
  obtain ⟨w, evidence⟩ := reached.evidence (execute_iff.mp run).1 connected
  exact ⟨last, w, reached, connected, evidence⟩

/-- Applied to an implementation with the original one-way contract, this recovers
evidence about the corresponding reference state, without equating private states. -/
public theorem covered_accepted_evidence (verified : VerifiedImplementation address)
    (covered : Covered verified x.input) {sent : List ServerSend}
    (run : Composition.execute verified.impl x.input = .done v)
    (success : v.world = some sent) :
    ∃ last w, ReferenceEnd address x v last ∧ last.stage = .connected ∧
      Evidence x.config last w := by
  rw [compose verified _ covered] at run
  exact accepted_evidence run success

/-- The original MissingFlight event cannot occur on any tape. -/
public theorem missingFlight_impossible (address : Vector UInt8 4)
    (sample : Ω → Sample) (policy : Policy Ω) (ω : Ω) :
    ¬ AtAccept address sample policy MissingFlight ω := by
  rintro ⟨v, run, _, sent, last, _, reached, connected, missing⟩
  exact missing (reached.evidence (execute_iff.mp run).1 connected)

/-- The exact first term of the original five-term bound is identically zero. -/
public theorem missingFlight_zero (address : Vector UInt8 4) (d : Law Ω)
    (sample : Ω → Sample) (policy : Policy Ω) :
    d.probability (AtAccept address sample policy MissingFlight) = 0 := by
  rw [← d.probability_false]
  exact d.probability_congr fun ω _ =>
    ⟨missingFlight_impossible address sample policy ω, False.elim⟩

/-- The implementation bound after eliminating the driver term. Coverage is
unchanged. No bound on the remaining cryptographic or policy terms is assumed. -/
public theorem risk_bound_four (verified : VerifiedImplementation address) (d : Law Ω)
    (sample : Ω → Sample) (policy : Policy Ω) (log : SigningLog Ω) :
    risk address verified.impl d sample policy ≤
      (d.probability (AtAccept address sample policy (Unauthorized policy)) +
       (d.probability (AtAccept address sample policy (NewMessage policy log)) +
        d.probability (AtAccept address sample policy (Unmatched policy log)))) +
      d.probability (fun ω => ¬ Covered verified (sample ω).input) := by
  have bound := risk_bound verified d sample policy log
  rw [missingFlight_zero, Rat.zero_add] at bound
  exact bound

/-- If every positive-weight trial is covered, only the three protocol terms remain. -/
public theorem risk_bound_covered (verified : VerifiedImplementation address) (d : Law Ω)
    (sample : Ω → Sample) (policy : Policy Ω) (log : SigningLog Ω)
    (covered : ∀ ω, d.support ω → Covered verified (sample ω).input) :
    risk address verified.impl d sample policy ≤
      d.probability (AtAccept address sample policy (Unauthorized policy)) +
       (d.probability (AtAccept address sample policy (NewMessage policy log)) +
        d.probability (AtAccept address sample policy (Unmatched policy log))) := by
  have zero : d.probability (fun ω => ¬ Covered verified (sample ω).input) = 0 := by
    rw [← d.probability_false]
    exact d.probability_congr fun ω pos => ⟨fun h => h (covered ω pos), False.elim⟩
  have bound := risk_bound_four verified d sample policy log
  rw [zero, Rat.add_zero] at bound
  exact bound

end Experiment
end TlsAuthentication
