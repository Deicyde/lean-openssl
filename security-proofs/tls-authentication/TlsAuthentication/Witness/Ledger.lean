module

public import TlsAuthentication.Witness.Construction
import all CertChain

/-!
# What the cryptographic games do and do not observe

Record a different effective revocation time for the same leaf. Neither the
public certificate bytes nor any private key, setup input, service operation,
network program, client execution, implementation or verification domain
changes. The eight games agree exactly. For an in-date leaf, the trust
obligation distinguishes these two CA records.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Composition Conditional Spec.TlsConn

attribute [local irreducible] law bytes key secret credential Spec.X509.decode Game.HostUse

namespace Ledger

@[expose] public def snapshot (c : Certificates) (atTime : Option Nat) : Authority :=
  ⟨[c.root], [], [⟨c.root, c.root, [], none⟩, ⟨c.root, c.leaf, [name], atTime⟩]⟩

@[expose] public def sampler (issue : Issuer) (atTime : Option Nat) : Enrollment Tape where
  width := 64
  seed := fun ω => ω.1.1
  generate := fun seed =>
    (profile issue seed, snapshot (chain issue seed) atTime, credential (secret seed))
  signWidth := 0

public theorem original (issue : Issuer) : sampler issue none = enrollment issue := rfl

public theorem signed (c : Certificates) (t : Option Nat) (k : Key) (msg : Bytes) :
    (snapshot c t).Signed k msg ↔ (book c).Signed k msg := by
  simp only [Authority.Signed, snapshot, book, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left]

public theorem forgery (c : Certificates) (t : Option Nat) (raw : Bytes) :
    (snapshot c t).Forgery raw ↔ (book c).Forgery raw := by
  simp only [Authority.Forgery, signed]
  rfl

variable (issue : Issuer) (r : Responder) (t : Option Nat)

public theorem same_input (ω : Tape) :
    authorityInput (deployment issue r).game (sampler issue t).book ω =
    authorityInput (deployment issue r).game (enrollment issue).book ω := rfl

public theorem same_ca (l : Limits) (ε : Rat) :
    AuthorityIntegrity (deployment issue r).game (sampler issue t).book l ε ↔
    AuthorityIntegrity (deployment issue r).game (enrollment issue).book l ε := by
  unfold AuthorityIntegrity
  apply forall_congr'
  intro player
  apply forall_congr'
  intro _
  suffices h : ∀ ω : Tape,
      let run := fun (en : Enrollment Tape) =>
        (Oracle.run player (authorityInput (deployment issue r).game en.book ω)
          (fun _ _ => ((), [])) ()).2.left
      ((sampler issue t).book ω).Forgery (run (sampler issue t)) ↔
      ((enrollment issue).book ω).Forgery (run (enrollment issue)) by
    exact iff_of_eq (congrArg (fun x => x ≤ ε)
      (law.probability_congr (fun ω _ => h ω)))
  intro ω
  exact forgery (chain issue ω.1.1) t _

/-- Equality of the game assumptions at precisely the same resources and
advantages. In particular, the DRBG auxiliary inputs also agree. -/
public theorem games_iff (q : Resources) (e : Advantages) :
    Primitives (deployment issue r) (plan issue r) (sampler issue t) q e ↔
    Primitives (deployment issue r) (plan issue r) (enrollment issue) q e := by
  constructor
  · intro g
    exact ⟨g.errors, g.generator, (same_ca issue r t _ _).mp g.ca, g.signature, g.hash,
      g.exchange, g.schedule, g.finished, g.record⟩
  · intro g
    exact ⟨g.errors, g.generator, (same_ca issue r t _ _).mpr g.ca, g.signature, g.hash,
      g.exchange, g.schedule, g.finished, g.record⟩

/-- The witness of validity is a fact about the raw bytes at the verification
time, independent of client acceptance. One supported draw suffices. -/
@[expose] public def InDate (issue : Issuer) : Prop :=
  ∃ seed : Bytes, seed.length = 64 ∧ ∃ cert,
    Spec.X509.decode (chain issue seed).leaf = some cert ∧
    Spec.CertChain.validityFailure (Spec.Calendar.DateTime.ofSeconds epoch) cert = none

public theorem revoked (current : InDate issue) :
    ¬ TrustPolicy (deployment issue r).game (sampler issue (some epoch)).book := by
  intro policy
  obtain ⟨seed, len, cert, read, dates⟩ := current
  obtain ⟨ω, hw, rfl⟩ := supported_seed seed len
  let c := chain issue ω.1.1
  let op : Issuance := ⟨c.root, c.leaf, [name], some epoch⟩
  have mem : op ∈ (snapshot c (some epoch)).issued :=
    List.mem_cons_of_mem _ (List.mem_singleton_self _)
  obtain ⟨_, _, child, _, decode, _, _, _, _, scope⟩ := (policy ω hw).2.2.2 op mem
  have eq : child = cert := Option.some.inj (decode.symm.trans read)
  subst child
  have later : epoch < epoch :=
    (scope dates).2.2 (.inr (List.mem_singleton_self _)) epoch rfl
  exact Nat.lt_irrefl _ later

/-- Changing the timestamp does not alter a single raw run or the price.
Even if all the games hold, every possible budget and relay fails the trust
clause of the revised enrollment. This is a conditional separation statement,
not a claim that the original deployment is impossible. -/
public theorem revoked_counterpart (v : VerifiedImplementation (deployment issue r).address)
    (current : InDate issue) {q : Resources} {e : Advantages}
    (games : Primitives (deployment issue r) (plan issue r) (enrollment issue) q e) :
    Primitives (deployment issue r) (plan issue r) (sampler issue (some epoch)) q e ∧
    ¬ Realizable (deployment issue r) (plan issue r) (sampler issue (some epoch)) v := by
  refine ⟨(games_iff issue r (some epoch) q e).mpr games, ?_⟩
  rintro ⟨_, _, _, h⟩
  exact revoked issue r current h.environment.trust

/-- With a fixed new revocation timestamp, every other part of an instance
transports unchanged. In particular, enrollment metadata remains constant
over draws. This equivalence is at the very same price and relay. -/
public theorem only_trust_changes {q : Resources} {e : Advantages}
    {v : VerifiedImplementation (deployment issue r).address}
    {a : (deployment issue r).Attacker}
    (originalInstance :
      Instance (deployment issue r) (plan issue r) (enrollment issue) v q e a) :
    Instance (deployment issue r) (plan issue r) (sampler issue t) v q e a ↔
      TrustPolicy (deployment issue r).game (sampler issue t).book := by
  refine ⟨fun h => h.environment.trust, ?_⟩
  intro trust
  have old := originalInstance.environment
  have registry : Registered (deployment issue r) (sampler issue t) :=
    ⟨fun _ _ => rfl, old.registry.handles, old.registry.ownership⟩
  have coins : IndependentCoins (deployment issue r) (plan issue r) (sampler issue t) :=
    ⟨old.coins.lengths, old.coins.seedLength, old.coins.joint, old.coins.host⟩
  have enrollment' : RandomizedEnrollment (deployment issue r) (sampler issue t) :=
    ⟨⟨{metadata with approvals := [([],none), ([name], t)]}, fun _ _ => rfl⟩,
      old.enrollment.target, old.enrollment.roots, old.enrollment.service, old.enrollment.authority⟩
  have cost : Adequate (deployment issue r) (plan issue r) (sampler issue t) q := by
    have prev := old.cost
    have size := prev.size
    exact ⟨⟨size.positive, size.sessions, size.network, size.host, size.material, size.routing,
      size.signing⟩, prev.exchange, prev.traffic, prev.depth, prev.simulation, prev.draws,
      prev.drawWork, prev.shares⟩
  exact ⟨⟨old.clock, old.capacity, registry, coins, enrollment', old.framing, trust,
    old.server, cost⟩, (games_iff issue r t q e).mpr originalInstance.primitives,
    originalInstance.small, originalInstance.delivery⟩

end Ledger
end TlsAuthentication.Witness.Site
