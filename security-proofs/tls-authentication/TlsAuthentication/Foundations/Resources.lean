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

/-- Proposed resource ceiling for the concrete reductions. These are conjectured
upper bounds, not measured costs or a consequence of the endpoint premises.
A proof must construct and cost each reduction under this exact ceiling. -/
@[expose] public def reductionLimits (n : Nat) : Limits where
  work := n ^ 4
  rounds := n ^ 2
  bytesPerPart := n

end TlsAuthentication.Foundations
