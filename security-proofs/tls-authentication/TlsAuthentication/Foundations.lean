module

public import TlsAuthentication.Foundations.Resources
public import TlsAuthentication.Foundations.Meter
public import TlsAuthentication.Foundations.Traffic
public import TlsAuthentication.Foundations.Framing
public import TlsAuthentication.Foundations.Enrollment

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
@[expose] public def Advantages.link (e : Advantages) (slots shares tests : Nat) : Rat :=
  let instances : Rat := 12 * (slots : Rat) * (shares + 1 : Nat)
  let tests : Rat := 2 * (tests : Rat)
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

/-- The pure arithmetic is executable without evaluating an astronomical
sample space. The two final arguments are the metering and coverage losses. -/
@[expose] public def price (slots shares tests : Nat) (e : Advantages)
    (overrun outside : Rat) : Budget where
  transcript := e.binding + 2 * overrun
  pki := e.issuance + overrun
  signature := e.signature + overrun
  session := e.link slots shares tests + overrun
  coverage := outside

/-- Charge long DRBG traces in every reduction that simulates them.
The multipliers come from share positions and network packet capacity,
independently of the size of a local endpoint circuit. -/
@[expose] public noncomputable def budget (d : Deployment Ω S)
    (v : VerifiedImplementation d.address) (plan : ServicePlan S)
    (q : Resources) (e : Advantages) : Budget :=
  price plan.slots q.shares (attempts d.limits) e
    (worst d (Meter.Overrun d q.draws)) (uncovered d v)

/-- Raw byte delivery with a successful return, before any peer or coverage test. -/
@[expose] public def Raw (d : Deployment Ω S) (relay : d.Attacker) : Ω → Prop :=
  Observed (spec d.address) (fun ω => (d.game.sample relay ω).input) fun ω view =>
    (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered (d.game.log relay ω view) view

/-- Joint success, using a private witness on the original reference run. -/
@[expose] public def Good (d : Deployment Ω S) (v : VerifiedImplementation d.address)
    (r : Recorder) (relay : d.Attacker) : Ω → Prop :=
  Observed (spec d.address) (fun ω => (d.game.sample relay ω).input) fun ω view =>
    Covered v (d.game.sample relay ω).input ∧ (Call.connect, Result.ret 1) ∈ view.log ∧
      Delivered (d.game.log relay ω view) view ∧ d.game.Agreement r relay ω view

/-- Completeness for a specified causal relay is only needed for the stronger
nonvacuity deliverable. Count raw, byte-delivered reference returns of 1. There
is no certificate, partner, freshness, coverage or agreement test in this mass. -/
@[expose] public def Interoperates (d : Deployment Ω S) (relay : d.Attacker)
    (threshold : Rat) : Prop :=
  (∀ ω view, d.law.support ω →
    Composition.execute (spec d.address) (d.game.sample relay ω).input = .done view →
    ∃ id, Relays id (d.game.log relay ω view) view) ∧
  threshold < d.law.probability (Raw d relay)

/-- Public, fixed numerical targets for this profile. An instantiation may
establish tighter bounds. Neither target is chosen from the observed result. -/
@[expose] public def maxRisk : Rat := 1 / 2^32
@[expose] public def minDelivery : Rat := 99 / 100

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

/-- A successful supported tape shared by both clients. The private state
and recorded exchange belong to the reference only. -/
@[expose] public def SharedSuccess (d : Deployment Ω S) (v : VerifiedImplementation d.address)
    (r : Recorder) (relay : d.Attacker) : Prop :=
  ∃ ω view, d.law.support ω ∧
    Composition.execute (spec d.address) (d.game.sample relay ω).input = .done view ∧
    Composition.execute v.impl (d.game.sample relay ω).input = .done view ∧
    Covered v (d.game.sample relay ω).input ∧ (Call.connect, Result.ret 1) ∈ view.log ∧
    Delivered (d.game.log relay ω view) view ∧ d.game.Agreement r relay ω view

/-- The headline guarantee includes both probabilities and an actual witness.
The exact inequality preserves the whole slack of the supplied instance. -/
public structure Assurance (d : Deployment Ω S) (v : VerifiedImplementation d.address)
    (r : Recorder) (relay : d.Attacker) (b : Budget) : Prop where
  full : d.game.FullSpec v r relay b
  small : b.total ≤ maxRisk
  success : minDelivery - maxRisk < d.law.probability (Good d v r relay)
  loss : d.law.probability (Raw d relay) ≤ d.law.probability (Good d v r relay) + b.total
  witness : SharedSuccess d v r relay

end TlsAuthentication.Foundations
