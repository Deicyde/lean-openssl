module

public import TlsAuthentication.Foundations.Randomness

/-!
# Enrollment before a nonuniform adversary sees any public keys

A single circuit is chosen for the whole experiment. It can see the resulting
certificates and handles as input, but cannot specialize its literal advice to
one draw. The bounds below concern the distribution of actual published keys.
Uniform seed bytes alone would allow a generator that ignores every byte.

This is an average over enrollment for one fixed service profile. It makes no
claim conditional on an already observed key or CA snapshot. A concrete
deployment must still supply independently justified policy data, a real
sampler and both signature-game bounds.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Spec.Tlsext

/-- Public policy metadata that remains fixed across enrollment. The order of
grants and approvals identifies the corresponding rows. The key material,
credential map, trust anchor bytes and issued certificate bytes may vary. -/
public structure EnrollmentProfile where
  host : Bytes
  epoch : Nat
  groups : List NamedGroup
  keyShareGroups : List NamedGroup
  schemes : List SignatureScheme
  grants : List (Bytes × Nat × Nat × Nat)
  approvals : List (List Bytes × Option Nat)

@[expose] public def EnrollmentProfile.ofInput (p : PublicInput) (ca : Authority) :
    EnrollmentProfile :=
  ⟨p.cfg.host, p.epoch, p.cfg.groups, p.cfg.keyShareGroups, p.cfg.signatureAlgorithms,
    p.directory.map (fun g => (g.name, g.certificateIndex, g.start, g.stop)),
    ca.issued.map (fun op => (op.names, op.revokedAt))⟩

/-- Count presence anywhere, even if a key changes handles or is aliased. -/
@[expose] public def ServiceKeyPresent (p : PublicInput) (k : Key) : Prop :=
  ∃ grant ∈ p.directory, grant.key = k

/-- Count all decoded issuer keys, including trust roots and intermediates.
The comparison uses the same key projection as `Authority.Forgery`. -/
@[expose] public def IssuerKeyPresent (ca : Authority) (k : Key) : Prop :=
  ∃ raw ∈ ca.issuers, ∃ cert, Spec.X509.decode raw = some cert ∧
    Authority.keyOf cert = some k

/-- The authority game's exact candidate event with one issuer key fixed. -/
@[expose] public def Authority.ForgeryUnder (ca : Authority) (raw : Bytes) (k : Key) : Prop :=
  ∃ der ∈ ca.issuers, ∃ issuer child,
    Spec.X509.decode der = some issuer ∧ Authority.keyOf issuer = some k ∧
    Spec.X509.decode raw = some child ∧ child.algorithmsMatch = true ∧
    Authority.AcceptsEdge issuer child ∧ ¬ ca.Signed k child.tbsOctets

/-- The full game may select the verifying key after the draw. -/
public theorem Authority.forgery_iff (ca : Authority) (raw : Bytes) :
    ca.Forgery raw ↔ ∃ k, ca.ForgeryUnder raw k := by
  constructor
  · rintro ⟨der, member, issuer, k, child, proof⟩
    exact ⟨k, der, member, issuer, child, proof⟩
  · rintro ⟨k, der, member, issuer, child, proof⟩
    exact ⟨der, member, issuer, k, child, proof⟩

/-- An ex ante ceiling for the probability that any one preselected key occurs
in an entire directory or authority snapshot. This is a sampling constraint,
not a bound on adaptive forgery after the directory has been revealed. -/
@[expose] public def keyMassLimit : Rat := 1 / 2^128

variable {Ω S : Type}

/-- Every draw uses the same policy metadata, with at least one active
credential for the target name and a populated CA snapshot. The service
and CA samplers must disperse their keys over the actual deployment law.
`Registered` ties the service directory to the same sampler as the CA book.
No predicate here inspects a client run, peer match or network adversary. -/
public structure RandomizedEnrollment (d : Deployment Ω S) (en : Enrollment Ω) : Prop where
  profile : ∃ fixed : EnrollmentProfile, ∀ ω, d.law.support ω →
    EnrollmentProfile.ofInput (d.publicInput ω) (en.book ω) = fixed
  target : ∀ ω, d.law.support ω →
    ∃ k, (d.publicInput ω).Allows (d.publicInput ω).cfg.host k
  roots : ∀ ω, d.law.support ω → (en.book ω).roots ≠ []
  service : ∀ k, d.law.probability (fun ω => ServiceKeyPresent (d.publicInput ω) k) ≤ keyMassLimit
  authority : ∀ k, d.law.probability (fun ω => IssuerKeyPresent (en.book ω) k) ≤ keyMassLimit

namespace RandomizedEnrollment

variable {d : Deployment Ω S} {en : Enrollment Ω}

private theorem cannot_be_everywhere {law : Law Ω} {P : Ω → Prop}
    (small : law.probability P ≤ keyMassLimit) (always : ∀ ω, law.support ω → P ω) : False := by
  have eq := law.probability_congr (P := P) (Q := fun _ => True)
    (fun ω hw => iff_true_intro (always ω hw))
  rw [eq, law.probability_true] at small
  exact Rat.not_lt.mpr small (by unfold keyMassLimit; decide +kernel)

/-- A list of preselected service keys can cover at most its length times
the one-key probability. This includes literal advice with many signatures. -/
public theorem dictionary_bound (h : RandomizedEnrollment d en) (keys : List Key) :
    d.law.probability (fun ω => ∃ k ∈ keys, ServiceKeyPresent (d.publicInput ω) k)
      ≤ (keys.length : Rat) * keyMassLimit := by
  induction keys with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, Law.probability_false,
      List.length_nil, show ((0 : Nat) : Rat) = 0 by rfl, Rat.zero_mul, Rat.le_refl]
  | cons k ks ih =>
    have bound := Rat.le_trans (Rat.add_le_add_right.mpr (h.service k))
      (Rat.add_le_add_left.mpr ih)
    rw [List.length_cons, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by rfl, Rat.add_mul, Rat.one_mul,
      Rat.add_comm]
    refine Rat.le_trans ?_ bound
    apply d.law.probability_le_add
    rintro ω _ absent ⟨key, selected, present⟩
    rcases List.mem_cons.mp selected with rfl | member
    · exact present
    · exact (absent ⟨key, member, present⟩).elim

/-- Any key dictionary that hits the directory on every supported draw must
have at least 2^128 entries. Repeating random tapes cannot evade this test. -/
public theorem covering_size (h : RandomizedEnrollment d en) (keys : List Key)
    (covers : ∀ ω, d.law.support ω → ∃ k ∈ keys, ServiceKeyPresent (d.publicInput ω) k) :
    2^128 ≤ keys.length := by
  have bound := h.dictionary_bound keys
  have eq := d.law.probability_congr
    (P := fun ω => ∃ k ∈ keys, ServiceKeyPresent (d.publicInput ω) k)
    (Q := fun _ => True) (fun ω hw => iff_true_intro (covers ω hw))
  rw [eq, d.law.probability_true, keyMassLimit] at bound
  have le := Rat.mul_le_mul_of_nonneg_right bound (by decide +kernel : (0 : Rat) ≤ 2^128)
  rw [Rat.one_mul, Rat.mul_assoc, Rat.div_mul_cancel (by decide +kernel : (2 : Rat)^128 ≠ 0),
    Rat.mul_one] at le
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_pow]
  exact le

/-- Changing a handle, alias or leaf encoding cannot hide a stable service key. -/
public theorem no_fixed_service (h : RandomizedEnrollment d en) (k : Key) :
    ¬ ∀ ω, d.law.support ω → ServiceKeyPresent (d.publicInput ω) k :=
  cannot_be_everywhere (h.service k)

/-- A fixed CA key is excluded even if the issuer certificate is re-encoded. -/
public theorem no_fixed_issuer (h : RandomizedEnrollment d en) (k : Key) :
    ¬ ∀ ω, d.law.support ω → IssuerKeyPresent (en.book ω) k :=
  cannot_be_everywhere (h.authority k)

/-- A uniform seed driving a constant public directory cannot qualify. -/
public theorem no_constant_directory (h : RandomizedEnrollment d en) (reg : Registered d en)
    (grants : List Grant) :
    ¬ ∀ ω, d.law.support ω → (en.generate (en.seed ω)).1.directory = grants := by
  intro constant
  have same (ω) (hw : d.law.support ω) : (d.publicInput ω).directory = grants := by
    have eq := constant ω hw
    rw [reg.sampled ω hw] at eq
    exact eq
  obtain ⟨ω, hw⟩ := d.law.exists_support
  obtain ⟨k, grant, hg, _, hk, _⟩ := h.target ω hw
  apply h.no_fixed_service k
  intro ω' hw'
  exact ⟨grant, by rw [same ω' hw', ← same ω hw]; exact hg, hk⟩

/-- With the trust-store checks, even one fixed root byte string violates the
CA sampling condition. This is independent of whether an unissued valid TBS
can be found for that root. -/
public theorem no_fixed_root (h : RandomizedEnrollment d en)
    (policy : TrustPolicy d.game en.book) (raw : Bytes) :
    ¬ ∀ ω, d.law.support ω → raw ∈ (en.book ω).roots := by
  intro constant
  have present (ω) (hw : d.law.support ω) : raw ∈ (en.book ω).issuers :=
    List.mem_append_left _ (constant ω hw)
  obtain ⟨ω, hw⟩ := d.law.exists_support
  obtain ⟨cert, k, decode, key, _⟩ := ((policy ω hw).2.2.1 raw (present ω hw)).2
  exact h.no_fixed_issuer k fun ω' hw' => ⟨raw, present ω' hw', cert, decode, key⟩

/-- A fixed candidate might verify under different issuers. The key bound
alone cannot exclude this. The signature integrity game remains necessary. -/
public theorem candidate_under_fixed_key (h : RandomizedEnrollment d en)
    (raw : Bytes) (k : Key) :
    d.law.probability (fun ω => (en.book ω).ForgeryUnder raw k) ≤ keyMassLimit := by
  refine Rat.le_trans ?_ (h.authority k)
  rw [← Rat.add_zero (d.law.probability (fun ω => IssuerKeyPresent (en.book ω) k)),
    ← d.law.probability_false]
  apply d.law.probability_le_add
  rintro ω _ _ ⟨der, member, issuer, _, decode, key, _⟩
  exact ⟨der, member, issuer, decode, key⟩

end RandomizedEnrollment
end TlsAuthentication.Foundations
