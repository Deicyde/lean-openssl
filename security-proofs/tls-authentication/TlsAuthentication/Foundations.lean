module

public import TlsAuthentication.Foundations.Resources
public import TlsAuthentication.Foundations.Meter

/-!
# The arithmetic and environmental interface of the conditional theorem

All definitions here are independent of the proof sketches. The numerical
losses are proposed targets for reductions, not checked upper bounds.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type}

/-- Concrete advantages in the eight games at the reduction resources. -/
public structure Advantages where
  generator : Rat
  authority : Rat
  signature : Rat
  hash : Rat
  exchange : Rat
  schedule : Rat
  finished : Rat
  record : Rat

@[expose] public def Advantages.Nonnegative (e : Advantages) : Prop :=
  0 ≤ e.generator ∧ 0 ≤ e.authority ∧ 0 ≤ e.signature ∧ 0 ≤ e.hash ∧
    0 ≤ e.exchange ∧ 0 ≤ e.schedule ∧ 0 ≤ e.finished ∧ 0 ≤ e.record

/-- Proposed union bound for extracting a fresh certificate edge from a
Certificate message. The pinned driver caps that message body at 16 KiB. -/
@[expose] public def Advantages.issuance (e : Advantages) : Rat := 16384 * e.authority

/-- A malformed but accepted transcript can also have an unauthorized leaf or
a new signature. The other branch pays for the random challenge and both hashes
(first ClientHello and transcript through Certificate). -/
@[expose] public def Advantages.binding (e : Advantages) : Rat :=
  e.issuance + e.signature + e.generator + 2 * e.hash

/-- Proposed loss for guessing a slot, a client share position, first or retry
offer, group and suite. Charge a further factor for directions and tests. The
last term counts collisions of independent 32-byte server randoms. -/
@[expose] public def Advantages.link (e : Advantages) (slots n : Nat) : Rat :=
  let instances : Rat := 12 * (slots : Rat) * (n + 1 : Nat)
  let tests : Rat := 2 * (n + 1 : Nat)
  e.generator + 2 * e.hash +
    instances * (e.exchange + e.schedule + tests * (e.finished + e.record)) +
    ((slots : Rat) * slots) / ((256 : Rat) ^ 32)

open scoped Classical in
/-- Maximum over programs of the joint probability of an event. Maximizing
integer masses before normalizing is exact even for repeated atoms. -/
@[expose] public noncomputable def worst (d : Deployment Ω S)
    (event : d.Attacker → Ω → Prop) : Rat :=
  let masses := (List.range (d.law.total + 1)).filter fun m =>
    decide (∃ a : d.Attacker, d.law.mass (event a) = m)
  ((masses.foldl Nat.max 0 : Nat) : Rat) / d.law.total

/-- Charge divergence or a completed branch outside the implementation domain. -/
@[expose] public noncomputable def uncovered (d : Deployment Ω S)
    (v : VerifiedImplementation d.address) : Rat :=
  worst d fun a ω => ¬ Covered v (d.game.sample a ω).input

/-- Charge long DRBG traces in every reduction that simulates them. Binding
also uses the PKI bound, so this conservative sum pays for its tail twice. -/
@[expose] public noncomputable def budget (d : Deployment Ω S)
    (v : VerifiedImplementation d.address) (plan : ServicePlan S)
    (n : Nat) (e : Advantages) : Budget where
  transcript := e.binding + 2 * worst d (Meter.Overrun d n)
  pki := e.issuance + worst d (Meter.Overrun d n)
  signature := e.signature + worst d (Meter.Overrun d n)
  session := e.link plan.slots n + worst d (Meter.Overrun d n)
  coverage := uncovered d v

/-- Completeness for a specified causal relay is only needed for the stronger
nonvacuity deliverable. Count raw, byte-delivered reference returns of 1. There
is no certificate, partner, freshness, coverage or agreement test in this mass. -/
@[expose] public def Interoperates (d : Deployment Ω S) (relay : d.Attacker)
    (threshold : Rat) : Prop :=
  (∀ ω view, d.law.support ω →
    Composition.execute (spec d.address) (d.game.sample relay ω).input = .done view →
    ∃ id, Relays id (d.game.log relay ω view) view) ∧
  threshold < d.law.probability
    (Observed (spec d.address) (fun ω => (d.game.sample relay ω).input) fun ω view =>
      (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered (d.game.log relay ω view) view)

/-- The recorder has to explain all successful reference executions, including
compromised runs. The reduction must construct it, not assume such a witness. -/
public structure Recording (d : Deployment Ω S) (r : Recorder) : Prop where
  erases : r.Erases
  all : d.game.CaptureAll r
  unique : d.game.UniqueCapture r
  time : d.game.ValidationTime r
  records : d.game.RecordFaithful r

/-- Consequences of the server and environment definitions. -/
public structure Model (d : Deployment Ω S) : Prop where
  entropy : d.game.HostLaw
  adversaries : d.game.AdversaryClass
  rounds : d.game.Bounded
  history : d.game.ServerHistory
  projection : d.game.HistoryProjection

/-- The four protocol events are conclusions of separate reductions. -/
public structure Reductions (d : Deployment Ω S) (r : Recorder) (b : Budget) : Prop where
  transcript : d.game.TranscriptBound r b
  authority : d.game.AuthorizationBound r b
  signature : d.game.SignatureBound r b
  session : d.game.SessionBound r b

/-- The implementation result follows the pinned one-way contract. The original
and stronger events are both bounded. The universal implication additionally
gives the complete previous target for every sufficiently reliable relay. -/
public structure Security (d : Deployment Ω S) (v : VerifiedImplementation d.address)
    (r : Recorder) (b : Budget) : Prop where
  model : Model d
  recorded : Recording d r
  reductions : Reductions d r b
  coverage : d.game.CoverageBound v b
  refines : d.game.Refines r
  reference : d.game.ReferenceSecurity r b
  implementation : d.game.Authentication v r b
  full : ∀ relay, Interoperates d relay b.total → d.game.FullSpec v r relay b

end TlsAuthentication.Foundations
