module

public import TlsAuthentication.Targets.Environment

/-!
# First-connect server authentication, statements only

The end goal is `Game.FullSpec` for a fixed, independently specified deployment.
`Game.Assemble` is the generic composition task. `Game.ClosedProfile` adds the
optional exact-zero claim about the original Unauthorized event.
See PROOF_TARGETS.md for the interpretation and outstanding proof tasks.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Experiment Composition

/-- Five upper bounds chosen for the whole adversary class, in exact rationals. -/
public structure Budget where
  transcript : Rat
  pki : Rat
  signature : Rat
  session : Rat
  coverage : Rat

@[expose] public def Budget.reference (e : Budget) : Rat :=
  e.transcript + e.pki + e.signature + e.session

@[expose] public def Budget.total (e : Budget) : Rat := e.reference + e.coverage

@[expose] public def Budget.Valid (e : Budget) : Prop :=
  0 ≤ e.transcript ∧ 0 ≤ e.pki ∧ 0 ≤ e.signature ∧ 0 ≤ e.session ∧ 0 ≤ e.coverage ∧
  e.total < 1

/-- Ordinary message freshness. A different signature on a previously signed
message under this key is charged to the session goal, even across schemes. -/
@[expose] public def Prior (h : History) (w : Flight) : Prop :=
  ∃ op, Entry.sign op ∈ h ∧ op.key = w.key ∧ op.input = Experiment.signedBytes w

namespace Game
variable {Ω S A : Type} (g : Game Ω S A)

/-- Only the recorded client flight, on a fresh accepting reference execution.
The proof of CaptureAll must independently exclude missing recordings. -/
@[expose] public def AtFlight (r : Recorder) (a : A)
    (test : PublicInput → History → State → Wire → Flight → Prop) : Ω → Prop :=
  Observed (spec g.address) (fun ω => (g.sample a ω).input) fun ω v =>
    let p := g.publicInput ω
    let h := g.log a ω v
    (Call.connect, Result.ret 1) ∈ v.log ∧ Fresh p h ∧
    ∃ last t b w, Captured r g.address (g.sample a ω) v last t b w ∧ test p h last b w

@[expose] public def TranscriptBound (r : Recorder) (e : Budget) : Prop :=
  ∀ a, g.law.probability (g.AtFlight r a fun _ _ _ b w => ¬ b.Binds w) ≤ e.transcript

/-- The key is tested against the directory even when the transcript check fails. -/
@[expose] public def AuthorizationBound (r : Recorder) (e : Budget) : Prop :=
  ∀ a, g.law.probability (g.AtFlight r a fun p _ _ _ w =>
    ¬ p.Allows p.cfg.host w.key) ≤ e.pki

@[expose] public def SignatureBound (r : Recorder) (e : Budget) : Prop :=
  ∀ a, g.law.probability (g.AtFlight r a fun p h _ b w =>
    b.Binds w ∧ p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ≤ e.signature

/-- Includes replays, collisions, wrong sessions, duplicate matches, altered
signatures on old messages and failures to link Finished to the signer. -/
@[expose] public def SessionBound (r : Recorder) (e : Budget) : Prop :=
  ∀ a, g.law.probability (g.AtFlight r a fun p h last b w =>
    b.Binds w ∧ p.Allows p.cfg.host w.key ∧ Prior h w ∧ ¬ UniquePeer p h last w b) ≤ e.session

@[expose] public def CoverageBound (v : VerifiedImplementation g.address) (e : Budget) : Prop :=
  ∀ a, g.law.probability (fun ω => ¬ Covered v (g.sample a ω).input) ≤ e.coverage

/-- No postselection on termination, coverage, acceptance or freshness. -/
@[expose] public noncomputable def strongRisk (i : Implementation) (r : Recorder) (a : A) : Rat :=
  g.law.probability (Observed i (fun ω => (g.sample a ω).input) (g.Bad r a))

/-- Establish the direction of inclusion on the reference. The original policy
uses a reference log, whereas Bad uses the observed run's own log. -/
@[expose] public def Refines (r : Recorder) : Prop :=
  ∀ a ω view, g.law.support ω →
    Composition.execute (spec g.address) (g.sample a ω).input = .done view →
    Experiment.Failure g.address (g.policy a) (g.sample a) ω view → g.Bad r a ω view

/-- Demand a real, covered successful path under a designated relay with no
compromise. A game in which all attempts fail cannot meet the final specification. -/
@[expose] public def Nonvacuous (v : VerifiedImplementation g.address) (r : Recorder)
    (relay : A) : Prop :=
  (∀ ω view, g.law.support ω →
    Composition.execute (spec g.address) (g.sample relay ω).input = .done view →
    ∃ id, Relays id (g.log relay ω view) view) ∧
  0 < g.law.probability (Observed (spec g.address) (fun ω => (g.sample relay ω).input)
    fun ω view => Covered v (g.sample relay ω).input ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered (g.log relay ω view) view ∧
      g.Agreement r relay ω view)

/-- First prove both bounds for the actual client specification. -/
@[expose] public def ReferenceSecurity (r : Recorder) (e : Budget) : Prop :=
  ∀ a, g.strongRisk (spec g.address) r a ≤ e.reference ∧
    risk g.address (spec g.address) g.law (g.sample a) (g.policy a) ≤ e.reference

/-- Both implementation guarantees. Only the reference replay has private state. -/
@[expose] public def Authentication (v : VerifiedImplementation g.address)
    (r : Recorder) (e : Budget) : Prop :=
  ∀ a, g.strongRisk v.impl r a ≤ e.total ∧
    risk g.address v.impl g.law (g.sample a) (g.policy a) ≤ e.total

/-- These are proof obligations for one deployment, not additional trusted axioms.
The deployment also fixes the interpreter, law and server independently of these claims. -/
public structure Obligations (g : Game Ω S A) (v : VerifiedImplementation g.address)
    (r : Recorder) (relay : A) (e : Budget) : Prop where
  budget : e.Valid
  publicKeys : g.Published
  adversaries : g.AdversaryClass
  rounds : g.Bounded
  time : g.Clock
  entropy : g.HostLaw
  draws : g.HostUse
  server : g.ServerHistory
  projection : g.HistoryProjection
  erasure : r.Erases
  capture : g.CaptureAll r
  unique : g.UniqueCapture r
  epoch : g.ValidationTime r
  records : g.RecordFaithful r
  live : g.Nonvacuous v r relay
  transcript : g.TranscriptBound r e
  pki : g.AuthorizationBound r e
  signature : g.SignatureBound r e
  session : g.SessionBound r e
  coverage : g.CoverageBound v e

/-- A reusable theorem to prove before the deployment reductions are available. -/
@[expose] public def Assemble (v : VerifiedImplementation g.address) (r : Recorder)
    (relay : A) (e : Budget) : Prop :=
  g.Obligations v r relay e →
    g.Refines r ∧ g.ReferenceSecurity r e ∧ g.Authentication v r e

/-- Final deliverable for the fixed deployment. Prove the premises too. -/
@[expose] public def FullSpec (v : VerifiedImplementation g.address) (r : Recorder)
    (relay : A) (e : Budget) : Prop :=
  g.Obligations v r relay e ∧ g.Refines r ∧ g.ReferenceSecurity r e ∧ g.Authentication v r e

/-- A sufficient route to both zero claims in a restricted deployment. The
universal certificate implication may be too strong for a given trust store. -/
@[expose] public def ClosedTrustTransfer (r : Recorder) (e : Budget) : Prop :=
  g.CaptureAll r → g.ValidationTime r → g.ReportedKeyUnique → g.ClosedTrust →
    e.pki = 0 → g.UnauthorizedZero ∧ g.AuthorizationBound r e

/-- Optional, strictly stronger deliverable. The legacy event quantifies over
every Evidence witness. A bound for the recorded flight alone does not settle it. -/
@[expose] public def ClosedProfile (v : VerifiedImplementation g.address) (r : Recorder)
    (relay : A) (e : Budget) : Prop :=
  g.FullSpec v r relay e ∧ e.pki = 0 ∧ g.UnauthorizedZero

end Game
end TlsAuthentication.Targets
