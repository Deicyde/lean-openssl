module

public import TlsAuthentication.Foundations.SessionProductSlice
public import TlsAuthentication.Foundations.OmissionReduction

/-!
# Pointwise conditions for the session game on the concrete product

No additional probability bounds occur here. A tester must work across
all draws. Its positive ideal runs must be covered by actual game events
for the fixed, charged players. Unobserved channel guesses do not have
to agree, and their challenge intervals may overlap across games.
-/

namespace TlsAuthentication.Foundations.Origins.SessionProduct
open Targets Composition Spec.TlsConn

variable {Ω S Ξ : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {r : Recorder} {n tests : Nat} {base : Law Ω} {joint : Law Ξ}

/-- The exact event at the first game boundary of a channel guess. -/
@[expose] public def starts (b : Branch joint q) (x : Ξ) : Prop :=
  b.failure x ∨ b.extracted false x

/-- The exact event at the first game boundary of a terminal guess. -/
@[expose] public def testsRecord (t : Terminal joint q) (x : Ξ) : Prop :=
  t.privacy.event (fun p => Channel.recordGuess t.suite p false) x

/-- Fixed branches and support-wise transitions to the actual game
outputs. These include transitions from ideal experiments even away
from the positive event of the initial generator tester. -/
public structure ChannelPrograms (joint : Law Ξ) (q : Resources) (tests : Nat) where
  branch : Branch joint q
  terminal : Fin (2 * tests) → Terminal joint q
  key : ∀ x, joint.support x → branch.extracted true x → branch.expanded false x
  application : ∀ x, joint.support x → branch.expanded true x →
    ∃ j, testsRecord (terminal j) x
  verification : ∀ j x, joint.support x →
    (terminal j).privacy.event (fun p => Channel.recordGuess (terminal j).suite p true) x →
      (terminal j).integrity.event (Channel.recordForgery (terminal j).suite) x ∨
      (terminal j).finish.event (Channel.tagForgery (terminal j).suite) x

/-- Choose the intermediate predicates directly from the players. -/
public theorem ChannelPrograms.covers (c : ChannelPrograms joint q tests) :
    c.branch.Covers (starts c.branch) tests := by
  let T := fun (i : Nat) (x : Ξ) => ∃ hi : i < 2 * tests, testsRecord (c.terminal ⟨i, hi⟩) x
  refine ⟨fun _ _ hit => hit, c.key, T, ?_, ?_⟩
  · intro x hx hit
    obtain ⟨j, pass⟩ := c.application x hx hit
    exact ⟨j.val, j.isLt, j.isLt, pass⟩
  · intro i hi
    refine ⟨c.terminal ⟨i, hi⟩, ?_, c.verification ⟨i, hi⟩⟩
    rintro x _ ⟨_, pass⟩
    exact pass

public abbrev HashPlayers (Ω : Type) (q : Resources) :=
  Fin 2 → (Ω × Bytes) × Bytes → EligiblePlayer (q.limits 1)

public abbrev Channels (base : Law Ω) (q : Resources) (n slots tests : Nat) :=
  Fin (12 * slots * (q.shares + 1)) → ChannelPrograms (law base q n) q tests

/-- The replayed ClientHello and the two transcript inputs of the
omission lemma are sufficient for a supported nonce-game output. -/
public theorem omission_hash (p : HashPlayers Ω q) (i : Fin 2) (x : Draw Ω) {cfg : Config}
    (h : IdealReplay cfg (nonce x) (p i (x.1, suffix x)).val) :
    TranscriptHash.Win (nonce x) (p i (x.1, suffix x)).val :=
  ideal_replay_win h

public theorem ideal_cases {slots : Nat} {P : Draw Ω → Prop}
    (p : HashPlayers Ω q) (c : Channels base q n slots tests)
    (cover : ∀ x, (law base q n).support x → P x →
      (∃ i, TranscriptHash.Win (nonce x) (p i (x.1, suffix x)).val) ∨
        (∃ j, starts (c j).branch x)) :
    IdealCases (law base q n) q slots tests P := by
  let H := fun (i : Nat) (x : Draw Ω) => ∃ hi : i < 2,
    TranscriptHash.Win (nonce x) (p ⟨i, hi⟩ (x.1, suffix x)).val
  let C := fun (j : Nat) (x : Draw Ω) => ∃ hj : j < 12 * slots * (q.shares + 1),
    starts (c ⟨j, hj⟩).branch x
  refine ⟨H, C, ?_, ?_, ?_⟩
  · intro x hx hit
    rcases cover x hx hit with ⟨i, win⟩ | ⟨j, start⟩
    · exact .inl ⟨i.val, i.isLt, i.isLt, win⟩
    · exact .inr ⟨j.val, j.isLt, j.isLt, start⟩
  · intro i hi
    refine ⟨nonceChallenge base q n (p ⟨i, hi⟩), ?_⟩
    rintro x _ ⟨_, win⟩
    exact win
  · intro j hj
    have branch := (c ⟨j, hj⟩).covers
    refine ⟨(c ⟨j, hj⟩).branch, ?_, branch.2⟩
    rintro x _ ⟨_, start⟩
    exact start

/-- Remaining circuit construction on the explicit trial. Every player
and every channel family is fixed before observing an execution. The
reserve may have any finite length, including zero. -/
@[expose] public def Programs (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (r : Recorder) : Prop :=
  ∀ a : d.Attacker, ∃ (n : Nat) (tester : EligiblePlayer q.generator)
      (p : HashPlayers Ω q) (c : Channels d.law q n plan.slots (attempts d.limits)),
    (∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω →
      d.game.AtFlight r a Divergence ω → ∀ bs : Bytes, bs.length = q.draws →
        Generator.Test d plan en ω tester.val false bs) ∧
    ∀ x, (law d.law q n).support x →
      Generator.Test d plan en (project x) tester.val true (Generator.tape x) →
      (∃ i, TranscriptHash.Win (nonce x) (p i (x.1, suffix x)).val) ∨
        (∃ j, starts (c j).branch x)

/-- The generator marginal, the nonce law, player independence, and
all intermediate event choices are supplied by this construction. -/
public theorem circuits (width : 32 ≤ q.draws) (build : Programs d plan en q r) :
    SessionCircuits d plan en q r := by
  intro a
  obtain ⟨n, tester, p, c, real, ideal⟩ := build a
  have joint := product d.law q n width
  refine ⟨Draw Ω, law d.law q n, project, Generator.tape, tester.val,
    joint, tester.property, ?_, ideal_cases p c ideal⟩
  intro x hx within hit
  exact real _ ((support _ _ _ _).mp hx).1 within hit _ (joint.1.1 x hx)

/-- Composition with the unchanged deployment and primitive security inputs. -/
public theorem session_bound (env : Conditional.Environment d plan en q)
    {e : Advantages} (sec : Conditional.Primitives d plan en q e)
    (build : Programs d plan en q r) (v : VerifiedImplementation d.address) :
    d.game.SessionBound r (budget d v plan q e) :=
  session_of_circuits env (circuits (Nat.le_trans (by decide) env.cost.draws) build)
    sec.generator sec.hash sec.exchange sec.schedule sec.finished sec.record v

end TlsAuthentication.Foundations.Origins.SessionProduct
