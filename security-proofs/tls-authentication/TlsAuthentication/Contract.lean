module

public import TlsAuthentication.Assembly
public import TlsAuthentication.Foundations.Population
public import TlsAuthentication.Foundations.Projection
public import TlsAuthentication.Foundations.RecordOpening
public import TlsAuthentication.Foundations.ServerLocal

/-!
# Inputs and residual proof tasks for one fixed deployment

The six tasks below are propositions, never global axioms. This module checks
the implication to both headline results without importing any proof sketches.
`Realizable` separately asks for a deployment satisfying all primitive,
environmental, cost, calibration and delivery hypotheses simultaneously.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn

variable {Ω S : Type}
attribute [local irreducible] Game.HostUse

/-- The service and policy must satisfy these constraints on the actual law,
irrespective of whether a network program succeeds. -/
public structure Environment (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) : Prop where
  clock : d.game.Clock
  capacity : d.game.HostUse
  registry : Registered d en
  coins : IndependentCoins d plan en
  enrollment : RandomizedEnrollment d en
  framing : FramingSafe d
  trust : TrustPolicy d.game en.book
  server : HonestServer d.game plan
  cost : Adequate d plan en q

/-- Eight concrete games. A zero-query game still charges the final answer.
Signing/disclosure shares the network depth. The transcript player can supply
the first offer on retry. Expansion can query all four roles on up to four
contexts. Each single-use flight has one server Finished. -/
public structure Primitives (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) : Prop where
  errors : e.Nonnegative
  generator : GeneratorSecurity d plan en q.generator e.generator
  ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority
  signature : SignatureSecurity d.game plan.signCoins plan.slots
    (q.limits d.limits.rounds) e.signature
  hash : TranscriptHashSecurity (q.limits 1) e.hash
  exchange : KeyExchangeSecurity (q.limits 0) e.exchange
  schedule : KeyScheduleSecurity (q.limits 16) e.schedule
  finished : FinishedSecurity (q.limits 1) e.finished
  record : RecordSecurity q.records e.record

/-- No TLS bad-event upper bound, peer match or recorder appears in these
premises. The total includes the measured worst uncovered and overrun masses.
The raw delivery threshold is fixed independently of the proposed bound. -/
public structure Instance (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (v : VerifiedImplementation d.address)
    (q : Resources) (e : Advantages) (relay : d.Attacker) : Prop where
  environment : Environment d plan en q
  primitives : Primitives d plan en q e
  small : (budget d v plan q e).total ≤ maxRisk
  delivery : Interoperates d relay minDelivery

/-- Fix the entire deployment, server, sampler and verified implementation
*before* asking for a witness. The budget, game bounds and a relay are all
that remain existential. No result for one client can populate another. -/
@[expose] public def Realizable (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (v : VerifiedImplementation d.address) : Prop :=
  ∃ (q : Resources) (e : Advantages) (relay : d.Attacker), Instance d plan en v q e relay

/-- The host law, class of network circuits, depth bound, local server
behavior and both log projections are consequences of the model. Only
single-use history, issuance and key-exchange provenance remain here. -/
public theorem model_of_origins {d : Deployment Ω S} {plan : ServicePlan S}
    {en : Enrollment Ω} (registry : Registered d en) (coins : IndependentCoins d plan en)
    (server : HonestServer d.game plan) (origin : d.game.ServerOrigins) : Model d :=
  ⟨host_law registry coins, adversary_class d, bounded d,
    ⟨server.serverLocal, origin⟩, server.projection⟩

/-- Each field is an independent task. The transcript argument can use the
authorization result. The session argument is only about previously signed
messages. Neither task may assume a TLS authentication bound. -/
public structure Remaining (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (v : VerifiedImplementation d.address)
    (q : Resources) (e : Advantages) : Prop where
  origins (hServer : HonestServer d.game plan) : d.game.ServerOrigins
  recording (hClock : d.game.Clock) (hFrame : FramingSafe d) :
    ∃ r, Recording d r
  authorization
    (env : Environment d plan en q)
    (hCA : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (hErrors : e.Nonnegative) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e)
  signature
    (env : Environment d plan en q)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (r : Recorder) (hr : Recording d r) :
    d.game.SignatureBound r (budget d v plan q e)
  transcript
    (env : Environment d plan en q)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en q.generator e.generator)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hHash : TranscriptHashSecurity (q.limits 1) e.hash)
    (r : Recorder) (hr : Recording d r)
    (hPKI : d.game.AuthorizationBound r (budget d v plan q e)) :
    d.game.TranscriptBound r (budget d v plan q e)
  session
    (env : Environment d plan en q)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en q.generator e.generator)
    (hHash : TranscriptHashSecurity (q.limits 1) e.hash)
    (hExchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (hSchedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (hFinished : FinishedSecurity (q.limits 1) e.finished)
    (hRecord : RecordSecurity q.records e.record)
    (r : Recorder) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan q e)

variable {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {v : VerifiedImplementation d.address} {q : Resources} {e : Advantages}
  {relay : d.Attacker}

/-- This consequence of the input certificate requires none of the six tasks.
An empty or fully uncovered reference experiment cannot be certified. -/
public theorem Instance.connect (h : Instance d plan en v q e relay) :
    ∃ ω view, d.law.support ω ∧
      Composition.execute (spec d.address) (d.game.sample relay ω).input = .done view ∧
      Composition.execute v.impl (d.game.sample relay ω).input = .done view ∧
      Composition.Covered v (d.game.sample relay ω).input ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧
      Delivered (d.game.log relay ω view) view ∧
      Fresh (d.publicInput ω) (d.game.log relay ω view) :=
  covered_success h.primitives.errors h.small h.delivery

/-- The complete composition, including both implementation risks, before
selecting any relay. The additional bound holds for every eligible program. -/
public theorem risk_from_six (tasks : Remaining d plan en v q e)
    (env : Environment d plan en q) (games : Primitives d plan en q e)
    (small : (budget d v plan q e).total ≤ maxRisk) :
    ∃ r : Recorder, Security d v r (budget d v plan q e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk := by
  have hm := model_of_origins env.registry env.coins env.server (tasks.origins env.server)
  obtain ⟨r, hr⟩ := tasks.recording env.clock env.framing
  have pki := tasks.authorization env games.ca games.errors r hr
  have sig := tasks.signature env games.signature r hr
  have bind := tasks.transcript env games.errors games.generator games.signature games.hash r hr pki
  have sess := tasks.session env games.errors games.generator games.hash games.exchange
    games.schedule games.finished games.record r hr
  have secure : Security d v r (budget d v plan q e) :=
    compose env.registry env.clock env.capacity games.errors hm hr ⟨bind, pki, sig, sess⟩
  exact ⟨r, secure, fun a => Rat.le_trans (secure.implementation a).1 small⟩

/-- The stronger statement both bounds attacks and produces a successful
supported tape with agreement and identical observable results. -/
public theorem full_from_six (tasks : Remaining d plan en v q e)
    (h : Instance d plan en v q e relay) :
    ∃ r : Recorder, Assurance d v r relay (budget d v plan q e) := by
  obtain ⟨r, secure, _⟩ := risk_from_six tasks h.environment h.primitives h.small
  exact ⟨r, assure secure h.small h.delivery⟩

/-- An empty class of qualifying experiments cannot satisfy this completion
criterion. It requires a witness for the fixed inputs as well as assurance
for every qualifying budget and relay for those same inputs. -/
@[expose] public def Complete (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (v : VerifiedImplementation d.address) : Prop :=
  Realizable d plan en v ∧
    ∀ (q : Resources) (e : Advantages) (relay : d.Attacker), Instance d plan en v q e relay →
      ∃ r : Recorder, Assurance d v r relay (budget d v plan q e)

public theorem complete_of_proofs (witness : Realizable d plan en v)
    (tasks : ∀ (q : Resources) (e : Advantages), Remaining d plan en v q e) :
    Complete d plan en v :=
  ⟨witness, fun q e _ h => full_from_six (tasks q e) h⟩

/-- Success of the fixed endpoints follows unconditionally from completion.
This implication exposes the exact consequence of the existential conjunct. -/
public theorem Complete.shared (h : Complete d plan en v) :
    ∃ (relay : d.Attacker) (r : Recorder), SharedSuccess d v r relay := by
  obtain ⟨q, e, relay, certified⟩ := h.1
  obtain ⟨r, result⟩ := h.2 q e relay certified
  exact ⟨relay, r, result.witness⟩

end TlsAuthentication.Conditional
