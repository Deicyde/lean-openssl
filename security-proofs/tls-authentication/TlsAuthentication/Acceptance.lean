module

public import TlsAuthentication.Experiment
public import TlsAuthentication.Connect
import all Spec
import all tls.Connection
import all tls.Connection.State

/-!
# Reference state at an observed acceptance

The end state is recovered only on the reference side. The proof uses the call list
chosen by the interactive environment, without assuming any relation on private states.
-/

namespace TlsAuthentication
open Spec.TlsConn Composition

/-- Running a fixed client with the same host answers and calls determines its end state. -/
public theorem Composition.Plays.unique {C Q R E : Type} {i : Spec.Implementation C Q R E}
    {host : Spec.Host} {k : Nat} {st a b : i.State} {qs : List Q} {rs : List R}
    (p : Plays i host k st qs rs a) (q : Plays i host k st qs rs b) : a = b := by
  induction p with
  | nil => cases q; rfl
  | cons hs _ ih =>
    cases q with
    | cons hs' rest =>
      rw [hs] at hs'
      cases hs'
      exact ih rest

namespace Experiment
variable {address : Vector UInt8 4} {x : Sample} {v : Observation}

/-- There is no freedom to choose a favorable reference state for a fixed observation. -/
public theorem ReferenceEnd.unique {a b : State} (p : ReferenceEnd address x v a)
    (q : ReferenceEnd address x v b) : a = b := by
  obtain ⟨start, setup, steps, _⟩ := p
  obtain ⟨start', setup', steps', _⟩ := q
  rw [setup] at setup'
  cases setup'
  exact steps.unique steps'

private theorem last_step {C Q R E : Type} {i : Spec.Implementation C Q R E}
    {host : Spec.Host} {k : Nat} {start last : i.State} {q : Q} {r : R}
    {pre : List (Q × R)}
    (p : Plays i host k start (pre.map Prod.fst ++ [q]) (pre.map Prod.snd ++ [r]) last) :
    ∃ mid j, stepAt i host j mid q = .done (last, r) := by
  induction pre generalizing k start with
  | nil =>
    cases p with
    | cons h rest =>
      cases rest
      exact ⟨_, _, h⟩
  | cons pair pre ih =>
    cases p with
    | cons _ rest => exact ih rest

/-- The first observed success of the reference client has a unique connected end state. -/
public theorem spec_acceptance (observed : Composition.execute (spec address) x.input = .done v)
    {sent : List ServerSend} (accepted : v.world = some sent) :
    ∃ last, ReferenceEnd address x v last ∧ last.handshakeDone = true ∧
      last.stage = .connected ∧ ∀ other, ReferenceEnd address x v other → other = last := by
  obtain ⟨branch, fixed⟩ := execute_iff.mp observed
  rw [accepted] at branch
  obtain ⟨pre, eq, _⟩ := first_success (p := x.schedule) (past := []) branch
  obtain ⟨start, last, init, plays, events⟩ := run_iff.mp fixed
  have reached : ReferenceEnd address x v last := ⟨start, init, plays, events⟩
  rw [eq, List.map_append, List.map_append] at plays
  obtain ⟨mid, j, finalStep⟩ := last_step (pre := pre) (q := Call.connect)
    (r := Result.ret 1) plays
  have ok := connect_success (address := address) (st := mid) (answers := x.host (j + 1))
    finalStep
  exact ⟨last, reached, ok.1, ok.2, fun _ other => other.unique reached⟩

/-- Every covered implementation acceptance reconstructs a unique connected state
of Axiom's client at the first successful connect. The state belongs to the reference
client, even if the implementation has an entirely different representation. -/
public theorem accepted_reference (verified : VerifiedImplementation address)
    (covered : Covered verified x.input)
    (observed : Composition.execute verified.impl x.input = .done v)
    {sent : List ServerSend} (accepted : v.world = some sent) :
    ∃ last, ReferenceEnd address x v last ∧ last.handshakeDone = true ∧
      last.stage = .connected ∧ ∀ other, ReferenceEnd address x v other → other = last := by
  rw [compose verified _ covered] at observed
  exact spec_acceptance observed accepted

/-- At a covered, fresh acceptance the only remaining failure is the absence of an
authorized matching send in the actual accumulated history. -/
public theorem failure_iff_no_partner {Ω : Type} {policy : Policy Ω} {sample : Ω → Sample}
    {ω : Ω} (verified : VerifiedImplementation address)
    (covered : Covered verified (sample ω).input)
    (observed : Composition.execute verified.impl (sample ω).input = .done v)
    {sent : List ServerSend} (accepted : v.world = some sent) (fresh : policy.fresh ω) :
    ∃ last, ReferenceEnd address (sample ω) v last ∧ last.stage = .connected ∧
      (Failure address policy sample ω v ↔
        ¬ ∃ peer ∈ sent, Partner policy ω (sample ω).config last peer) := by
  obtain ⟨last, reached, _, connected, unique⟩ :=
    accepted_reference verified covered observed accepted
  refine ⟨last, reached, connected, ?_, ?_⟩
  · rintro ⟨_, sent', eq, noMatch⟩ partner
    rw [accepted] at eq
    cases eq
    exact noMatch ⟨last, reached, connected, partner⟩
  · intro noPartner
    refine ⟨fresh, sent, accepted, ?_⟩
    rintro ⟨other, reaches, _, partner⟩
    cases unique other reaches
    exact noPartner partner

end Experiment
end TlsAuthentication
