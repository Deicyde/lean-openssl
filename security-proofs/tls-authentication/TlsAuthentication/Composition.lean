module

public import TlsAuthentication.Replay
public import TlsAuthentication.Probability
import all HostComp
import all Partial

/-!
# Adaptive composition for the public verification interface

Fix all random tapes first. The environment chooses each call from the replies so far.
The client really executes setup once and threads its private state through the calls.
At the end we recover a single fixed list to which `VerifiedImplementation.correct`
applies. No intermediate state relation or prefix-closure of assumptions is required.
-/

namespace TlsAuthentication.Composition
open Spec

variable {C Q R E W Ω : Type}

/-- A well-founded interactive environment. Its private state (for example, records of
honest server sends) can be carried in the continuation and returned at a leaf. Only
the reply is available to the continuation. The client's events are read at the end. -/
public inductive Plan (Q R W : Type) where
  | stop (world : W)
  | ask (call : Q) (next : R → Plan Q R W)

/-- A single sample of the joint game, including all host answers in their original order. -/
public structure Trial (C Q R W : Type) where
  config : C
  host : Host
  plan : Plan Q R W

/-- The complete record for the security experiment. `world` can remain private to the
experiment. The client state and its private sequence of host requests are absent. -/
public structure View (Q R E W : Type) where
  log : List (Q × R)
  world : W
  events : List E

/-- Run the actual client one step at a time. Neither replay nor an oracle for future
observations is used to decide what the next call should be. -/
@[expose] public def interact (i : Implementation C Q R E) (host : Host) :
    Plan Q R W → Nat → i.State → Partial (View Q R E W)
  | .stop w, _, st => .done ⟨[], w, i.extractEvents st⟩
  | .ask q next, k, st =>
    match stepAt i host k st q with
    | .loops => .loops
    | .done (st', r) =>
      match interact i host (next r) (k + 1) st' with
      | .loops => .loops
      | .done v => .done { v with log := (q,r) :: v.log }

@[expose] public def execute (i : Implementation C Q R E) (x : Trial C Q R W) :
    Partial (View Q R E W) :=
  match (i.setup x.config).run.run (x.host 0) with
  | .loops => .loops
  | .done st => interact i x.host x.plan 0 st

/-- A certificate that the observed answers select exactly this branch of the environment. -/
public inductive Branch : Plan Q R W → List (Q × R) → W → Prop where
  | stop {w} : Branch (.stop w) [] w
  | ask {q next r rest w} (h : Branch (next r) rest w) :
      Branch (.ask q next) ((q,r) :: rest) w

private theorem interact_iff {i : Implementation C Q R E} {host : Host}
    {p : Plan Q R W} {k : Nat} {st : i.State} {v : View Q R E W} :
    interact i host p k st = .done v ↔
      Branch p v.log v.world ∧ ∃ last,
        Plays i host k st (v.log.map Prod.fst) (v.log.map Prod.snd) last ∧
        i.extractEvents last = v.events := by
  induction p generalizing k st v with
  | stop w =>
    constructor
    · intro h
      rw [interact] at h
      cases h
      exact ⟨.stop, st, .nil, rfl⟩
    · obtain ⟨log, world, es⟩ := v
      rintro ⟨branch, last, steps, events⟩
      cases branch
      cases steps
      rw [interact]
      cases events
      rfl
  | ask q next ih =>
    constructor
    · intro h
      rw [interact] at h
      cases step : stepAt i host k st q with
      | loops => rw [step] at h; cases h
      | done pair =>
        obtain ⟨st', r⟩ := pair
        rw [step] at h
        dsimp only at h
        cases rest : interact i host (next r) (k + 1) st' with
        | loops => rw [rest] at h; cases h
        | done tail =>
          rw [rest] at h
          cases h
          obtain ⟨branch, last, path, es⟩ := (ih r).mp rest
          exact ⟨.ask branch, last, .cons step path, es⟩
    · obtain ⟨log, world, es⟩ := v
      rintro ⟨branch, last, steps, events⟩
      cases branch with
      | @ask _ _ r tail _ branch =>
        cases steps with
        | cons step rest =>
          have h := (ih r (v := ⟨tail, world, es⟩)).mpr ⟨branch, last, rest, events⟩
          rw [interact, step]
          dsimp only
          rw [h]

/-- A completed adaptive experiment is exactly a consistent environment branch together
with the corresponding fixed-list run of the original implementation. -/
public theorem execute_iff {i : Implementation C Q R E} {x : Trial C Q R W}
    {v : View Q R E W} :
    execute i x = .done v ↔ Branch x.plan v.log v.world ∧
      i.run x.config x.host (v.log.map Prod.fst) = .done (v.log.map Prod.snd, v.events) := by
  rw [execute, run_iff]
  cases setup : (i.setup x.config).run.run (x.host 0) with
  | loops =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, h, _⟩; cases h
  | done st =>
    change interact i x.host x.plan 0 st = _ ↔ _
    rw [interact_iff]
    constructor
    · rintro ⟨branch, last, steps, events⟩
      exact ⟨branch, st, last, rfl, steps, events⟩
    · rintro ⟨branch, _, last, eq, steps, events⟩
      cases eq
      exact ⟨branch, last, steps, events⟩

variable {s : Implementation C Q R E}

/-- Only the specification's completed, selected branch must meet the implementation's
declared assumptions. This condition contains no claim about the implementation's run. -/
@[expose] public def Covered (verified : VerifiedImplementation s) (x : Trial C Q R W) : Prop :=
  ∃ v, execute s x = .done v ∧
    verified.assumptions x.config x.host (v.log.map Prod.fst) (v.log.map Prod.snd) v.events

/-- Adaptive composition from the original one-way, fixed-list theorem. The two clients
may have unrelated state types. Host part zero is setup, and call k uses part k + 1. -/
public theorem compose (verified : VerifiedImplementation s) (x : Trial C Q R W)
    (covered : Covered verified x) : execute verified.impl x = execute s x := by
  obtain ⟨v, hs, eligible⟩ := covered
  obtain ⟨branch, fixed⟩ := execute_iff.mp hs
  exact (execute_iff.mpr ⟨branch, verified.correct _ _ _ _ _ eligible fixed⟩).trans hs.symm

/-- Any predicate of the completed view and the shared random tape can be used as an
event. A looping experiment has no completed view. -/
@[expose] public def Observed (i : Implementation C Q R E) (sample : Ω → Trial C Q R W)
    (event : Ω → View Q R E W → Prop) (ω : Ω) : Prop :=
  ∃ v, execute i (sample ω) = .done v ∧ event ω v

/-- Exact transfer of probabilities on finite joint laws with full support coverage. -/
public theorem probability_eq (verified : VerifiedImplementation s) (d : Law Ω)
    (sample : Ω → Trial C Q R W) (event : Ω → View Q R E W → Prop)
    (covered : ∀ ω, d.support ω → Covered verified (sample ω)) :
    d.probability (Observed verified.impl sample event) =
      d.probability (Observed s sample event) := by
  apply d.probability_congr
  intro ω mem
  unfold Observed
  rw [compose verified _ (covered ω mem)]

/-- Charge uncovered or divergent specification runs at their entire probability.
In particular, a looping specification cannot silently rule out implementation success. -/
public theorem probability_le (verified : VerifiedImplementation s) (d : Law Ω)
    (sample : Ω → Trial C Q R W) (event : Ω → View Q R E W → Prop) :
    d.probability (Observed verified.impl sample event) ≤
      d.probability (Observed s sample event) +
      d.probability (fun ω => ¬ Covered verified (sample ω)) := by
  apply d.probability_le_add
  intro ω _ hn
  unfold Observed
  rw [compose verified _ (Classical.byContradiction hn)]
  exact id

end TlsAuthentication.Composition
