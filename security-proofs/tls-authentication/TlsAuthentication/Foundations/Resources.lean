module

public import TlsAuthentication.Foundations.Randomness
public import TlsAuthentication.Foundations.Signatures

/-!
# Public algorithms and finite resource accounting

The concrete client is fixed. The user-supplied service router, hello builder
and signing routine must admit finite circuits at the declared cost. No cost
assumption here quantifies over reduction success or over the TLS failure event.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Spec.TlsConn Spec.Tlsext

namespace Cost

/-- A straight-line program with a variable-length output. Addresses and all
literal bits are charged using the same convention as the network adversary. -/
public structure Code where
  gates : List (Nat × Nat)
  count : List Nat
  out : List Nat

@[expose] public def Code.size (c : Code) : Nat :=
  Circuit.indicesSize (c.gates.flatMap fun p => [p.1, p.2]) +
    Circuit.indicesSize c.count + Circuit.indicesSize c.out

@[expose] public def Code.eval (c : Code) (input : Circuit.Bits) : Circuit.Bits :=
  let bits := Circuit.gates input c.gates
  (c.out.take (Circuit.readNat bits c.count)).map (Circuit.wire bits)

@[expose] public def incoming (m : Incoming) : Circuit.Bits :=
  m.endsRecord :: Circuit.octets (Wire.bytes m.toHandshake)

@[expose] public def slotBits (slot : Service.Slot) : Circuit.Bits :=
  [slot.consumed] ++ Circuit.octets slot.pending ++
  match slot.retry with
  | none => [false]
  | some (first, hrr) => [true] ++ Circuit.octets (Wire.bytes first) ++ incoming hrr

/-- On issue the key can be recovered from the exact public leaf in the draft. -/
@[expose] public def directive : Service.Directive → Circuit.Bits
  | .buffer => [false, false]
  | .reject => [false, true]
  | .retry first retry => [true, false] ++ Circuit.octets (Wire.bytes first) ++ incoming retry
  | .issue draft =>
    [true, true] ++ Circuit.octets (Wire.bytes draft.offer) ++ Circuit.natBits draft.group.toNat ++
    Circuit.octets draft.name ++ Circuit.natBits draft.algorithm.toNat ++ incoming draft.extensions ++
    Circuit.vectorBits incoming draft.request.toList ++ incoming draft.certificate

/-- The policy and the public hello constructor must work with only the inputs
of the advertised service. This includes every possible accumulated request of
a bounded program and all public shares for the two supported groups. -/
@[expose] public def Routing {Ω S : Type} (d : Deployment Ω S) (plan : ServicePlan S)
    (cap : Nat) : Prop :=
  ∃ choose hello : Code, choose.size ≤ cap ∧ hello.size ≤ cap ∧
    ∀ ω, d.law.support ω → ∀ id, id < plan.slots → ∀ slot : Service.Slot,
      slot.pending.length ≤ d.limits.work →
      (∀ first hrr, slot.retry = some (first, hrr) →
        ∃ raw : Bytes, raw.length ≤ d.limits.work ∧ Service.RetryStep { pending := raw } first hrr) →
      let p := d.publicInput ω
      let input := Circuit.initialBits p ++ Circuit.natBits id ++ slotBits slot
      choose.eval input = directive (plan.choose p id slot) ∧
      ∀ draft, plan.choose p id slot = .issue draft →
        ∀ random share : Bytes, random.length = 32 → share.length ≤ 65535 →
        hello.eval (input ++ Circuit.octets random ++ Circuit.octets share) =
          incoming (plan.hello p slot draft random share)

/-- This circuit is given the secret explicitly. It is for private offline
simulation where a credential is available. It gives no secret to the attacker. -/
@[expose] public def Signing {Ω S : Type} (d : Deployment Ω S) (en : Enrollment Ω)
    (cap : Nat) : Prop :=
  ∃ c : Code, c.size ≤ cap ∧ ∀ ω, d.law.support ω → ∀ k sk,
    d.server.credential (d.initial ω) k = some sk →
    ∀ i alg, Signatures.scheme i = some alg → ∀ msg coins : Bytes,
      msg.length ≤ 64 + "TLS 1.3, server CertificateVerify".toUTF8.toList.length + 1 + 48 → coins.length = en.signWidth →
      c.eval (Circuit.octets sk ++ Circuit.natBits alg.toNat ++
        Circuit.octets msg ++ Circuit.octets coins) =
        match d.server.sign sk alg msg coins with
        | none => [false]
        | some sig => true :: Circuit.octets sig

/-- The exact exchange operations, including deterministic rejection sampling,
must be realizable within the chosen endpoint cost. This is a local functional
specification, independent of transcript events and of primitive advantages. -/
@[expose] public def optional (f : α → Circuit.Bits) : Option α → Circuit.Bits
  | none => [false]
  | some x => true :: f x

@[expose] public def privateKey : PrivateKey → Circuit.Bits
  | .x25519 k => false :: Circuit.octets k.toList
  | .x25519MlKem768 dk k => true :: (Circuit.octets dk.toList ++ Circuit.octets k.toList)

/-- Includes processing hostile shares. No claim that a draw count bounds
the work of SampleNTTFrom or the deterministic decapsulation algorithm. -/
@[expose] public def Exchange (cap : Nat) : Prop :=
  ∃ generate respond finish : Code,
    generate.size ≤ cap ∧ respond.size ≤ cap ∧ finish.size ≤ cap ∧
    ∀ group ∈ supportedGroups, ∀ seeds : Bytes,
      seeds.length = Channel.clientWidth group →
      let arg := Circuit.natBits group.toNat ++ Circuit.octets seeds
      generate.eval arg = optional (fun x => Circuit.octets x.1 ++ privateKey x.2)
        (Channel.clientExchange group seeds) ∧
      (∀ peer coins : Bytes, peer.length < 2^16 → coins.length = Channel.serverWidth group →
        respond.eval (Circuit.natBits group.toNat ++ Circuit.octets peer ++ Circuit.octets coins) =
          optional (fun x => Circuit.octets x.1 ++ Circuit.octets x.2)
            (Channel.serverExchange group peer coins)) ∧
      ∀ share sk, Channel.clientExchange group seeds = some (share, sk) →
        ∀ peer : Bytes, peer.length < 2^16 →
          finish.eval (privateKey sk ++ Circuit.octets peer) =
            optional Circuit.octets (sk.sharedSecret peer)

end Cost

variable {Ω S : Type}

/-- A bound on the free parameters of the simulation. The actual overhead of the
reductions, including the fixed Axiom algorithms, is a theorem obligation below. -/
public structure EndpointSize (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (n : Nat) : Prop where
  positive : 1 < n
  sessions : 0 < plan.slots ∧ plan.slots ≤ n
  network : d.limits.work + d.limits.rounds + 1 ≤ n
  host : (d.limits.rounds + 1) * d.limits.bytesPerPart ≤ n
  material : ∀ ω, d.law.support ω →
    (authorityInput d.game en.book ω).length + (serviceTape d plan ω).length ≤ n
  routing : Cost.Routing d plan n
  signing : Cost.Signing d en n

/-- Independent units. The endpoint size bounds a single local algorithm.
Work counts the full description bits of one reduction. Draws count requests
plus bytes. Shares counts positions in the initial offer, before a possible
retry. None of these numbers sets the number of seals under a record key. -/
public structure Resources where
  endpoint : Nat
  work : Nat
  draws : Nat
  shares : Nat

namespace Resources

/-- Oracle.Eligible reads work and rounds. Host capacity belongs to the network
experiment. GeneratorSecurity separately uses the third field as total tape width. -/
@[expose] public def limits (q : Resources) (calls : Nat) : Limits := ⟨q.work, calls, 0⟩

@[expose] public def generator (q : Resources) : Limits := ⟨q.work, q.draws, q.draws⟩

@[expose] public def records (q : Resources) : Limits := q.limits Channel.maxSeals

/-- One final forgery test is separate from the honest seal queries. -/
public theorem record_calls (q : Resources) (p : Oracle.Player) (h : Oracle.Eligible q.records p) :
    p.queries.length ≤ 16 := h.1

/-- A larger simulator cannot buy extra encryption queries. -/
public theorem records_work_independent (q : Resources) (w : Nat) :
    ({q with work := w}).records.rounds = q.records.rounds := rfl

/-- A request for the old 2^38-query privacy experiment is outside this game. -/
public theorem excludes_old_volume (q : Resources) (p : Oracle.Player)
    (many : 2^38 ≤ p.queries.length) : ¬ Oracle.Eligible q.records p := by
  intro h
  have := record_calls q p h
  omega

end Resources

/-- Per program, allow a test for every possible delivered byte plus one.
The final proof must account for the location and sequence of actual tests. -/
@[expose] public def attempts (l : Limits) : Nat := l.work / 24 + 1

/-- A nontrivial network class and local circuit evidence. The lower bounds
exclude an empty or deliberately tiny traffic class. Composing these circuits
and costing all hybrid branches is still work for each reduction. -/
public structure Adequate (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) : Prop where
  size : EndpointSize d plan en q.endpoint
  exchange : Cost.Exchange q.endpoint
  traffic : 2^24 ≤ d.limits.work
  depth : 64 ≤ d.limits.rounds
  simulation : q.endpoint * (d.limits.rounds + 1) ≤ q.work
  draws : 4096 ≤ q.draws
  drawWork : 24 * q.draws ≤ q.work
  shares : ∀ ω, d.law.support ω → (d.publicInput ω).cfg.keyShareGroups.length ≤ q.shares

end TlsAuthentication.Foundations
