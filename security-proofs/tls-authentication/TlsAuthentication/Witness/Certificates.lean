module

public import TlsAuthentication.Witness.Site
public import TlsAuthentication.Witness.Dispersion
import all CertChain
import all tls.CertificatePolicy

/-!
# A two-certificate inventory and its enrollment obligations

The issuer receives the first 32 bytes and the service public key.
The issuer must ensure separation on *every* supported draw. In particular,
two unfiltered Ed25519 seeds do not work, even if their joint law is ideal.
-/

namespace TlsAuthentication.Witness.Site
open Targets Composition Foundations

attribute [local irreducible] law key secret credential publicKey Spec.X509.decode
  bytes
variable (issue : Issuer) (r : Responder)

/-- The published leaf actually contains the key derived from the second half. -/
@[expose] public def LeafKey : Prop := ∀ seed : Bytes, seed.length = 64 →
  ∃ cert, Spec.X509.decode (chain issue seed).leaf = some cert ∧
    Authority.keyOf cert = some (key seed)

public theorem registered (leaf : LeafKey issue) :
    Registered (deployment issue r) (enrollment issue) where
  sampled := fun _ _ => rfl
  handles := by
    intro ω hw
    constructor
    · intro g hg
      obtain ⟨cert, dec, pk⟩ := leaf ω.1.1 ((support ω).mp hw).1.1
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨_, cert, rfl, dec, pk⟩
    · intro k sk found
      exact ⟨grant ω.1.1, List.mem_singleton_self _, credential_key ω.1.1 k sk found⟩
  ownership := by
    intro ω _ g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨secret ω.1.1, credential_found (derives ω.1.1), derives ω.1.1⟩

public theorem secret_drop (seed : Bytes) (h : seed.length = 64) :
    secret seed = seed.drop 32 := by
  apply List.ext_getElem
  · simp [secret, h]
  intro i hi hj
  have lt : 32 + i < seed.length := by simp [List.length_drop] at hj; omega
  simp [secret, half, List.getElem?_eq_getElem lt]

/-- Deterministic counting conditions. A list may overcount the preimage.
The service condition concerns the actual upstream Ed25519 key derivation.
The issuer condition counts the keys of decoded roots and permits separation
logic depending on the service public key. -/
@[expose] public def ServiceFibers : Prop :=
  ∀ k : Key, ∃ xs : List Bytes, xs.length ≤ 2^128 ∧
    ∀ sk : Bytes, sk.length = 32 → publicKey sk = some k → sk ∈ xs

@[expose] public def RootFibers : Prop :=
  ∀ k : Key, ∃ xs : List Bytes, xs.length ≤ 2^384 ∧
    ∀ seed : Bytes, seed.length = 64 →
      (∃ root, Spec.X509.decode (chain issue seed).root = some root ∧
        Authority.keyOf root = some k) → seed ∈ xs

@[expose] public def metadata : EnrollmentProfile :=
  ⟨name, epoch, [.x25519], [.x25519], [.ed25519], [(name,0,0,epoch+1)],
    [([],none), ([name],none)]⟩

public theorem fixed_profile (seed : Bytes) :
    EnrollmentProfile.ofInput (profile issue seed) (book (chain issue seed)) = metadata := rfl

public theorem randomized (service : ServiceFibers) (roots : RootFibers issue) :
    RandomizedEnrollment (deployment issue r) (enrollment issue) where
  profile := ⟨metadata, fun ω _ => fixed_profile issue ω.1.1⟩
  target := fun ω _ => ⟨key ω.1.1, active issue _⟩
  roots := fun _ _ => List.cons_ne_nil _ _
  service := by
    intro k
    let event := fun seed => ServiceKeyPresent (profile issue seed) k
    change law.probability (fun ω => event ω.1.1) ≤ keyMassLimit
    rw [seed_law event]
    have mass := small_fiber_drop (fun sk => publicKey sk = some k) (service k)
    have eq := (bytes 64).probability_congr (P := event)
      (Q := fun seed => publicKey (seed.drop 32) = some k) (by
        intro seed hs
        rw [← secret_drop seed ((bytes_support _ _).mp hs), derives]
        simp [event, ServiceKeyPresent, profile, grant])
    rw [eq]
    exact mass
  authority := by
    intro k
    let event := fun seed => IssuerKeyPresent (book (chain issue seed)) k
    change law.probability (fun ω => event ω.1.1) ≤ keyMassLimit
    rw [seed_law event]
    apply small_fiber event
    obtain ⟨xs, len, cover⟩ := roots k
    refine ⟨xs, len, ?_⟩
    rintro seed h ⟨raw, member, found⟩
    cases List.mem_singleton.mp member
    exact cover seed h found

/-- A single pair of decoded certificates. These are the local checks needed
for issuance policy. Successful live validation also needs dates, the DNS
identity on the leaf and all the other checks of the client. -/
public structure Inventory (c : Certificates) (service : Key) where
  root : Spec.X509.Certificate
  leaf : Spec.X509.Certificate
  ca : Key
  readRoot : Spec.X509.decode c.root = some root
  readLeaf : Spec.X509.decode c.leaf = some leaf
  caKey : Authority.keyOf root = some ca
  serviceKey : Authority.keyOf leaf = some service
  separate : service ≠ ca
  authority : Spec.CertChain.caForm root ≠ none
  endpoint : Spec.CertChain.caForm leaf = none
  notTarget : Spec.CertMatch.checkServiceIdentity (Spec.TlsClient.presentedIdentifiers root)
    (.dnsId name) = false
  selfName : Spec.X509.namesMatch root.tbsCertificate.subject root.tbsCertificate.issuer = true
  leafName : Spec.X509.namesMatch root.tbsCertificate.subject leaf.tbsCertificate.issuer = true
  selfAlg : root.algorithmsMatch = true
  leafAlg : leaf.algorithmsMatch = true
  selfSig : Spec.Keys.certificateSignedBy root.tbsCertificate.subjectPublicKeyInfo root = true
  leafSig : Spec.Keys.certificateSignedBy root.tbsCertificate.subjectPublicKeyInfo leaf = true

public abbrev InventoryFor :=
  ∀ seed : Bytes, seed.length = 64 → Inventory (chain issue seed) (key seed)

public theorem leaf_key (valid : InventoryFor issue) : LeafKey issue := by
  intro seed hs
  let i := valid seed hs
  exact ⟨i.leaf, i.readLeaf, i.serviceKey⟩

public theorem trust (valid : InventoryFor issue) :
    TrustPolicy (deployment issue r).game (enrollment issue).book := by
  intro ω hw
  let seed := ω.1.1
  let c := chain issue seed
  let i := valid seed ((support ω).mp hw).1.1
  have rootMem : c.root ∈ (book c).issuers := List.mem_singleton_self _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (config c.root).anchors = [c.root]
    simp [config, show Spec.X509.decode c.root = some i.root from i.readRoot]
  · intro raw member
    cases List.mem_singleton.mp member
    exact ⟨⟨c.root, c.root, [], none⟩, List.mem_cons_self, rfl, rfl⟩
  · intro raw member
    cases List.mem_singleton.mp member
    refine ⟨.root (List.mem_singleton_self _), i.root, i.ca, i.readRoot, i.caKey,
      i.authority, ?_, ?_⟩
    · change credential (secret seed) i.ca = none
      cases h : credential (secret seed) i.ca with
      | none => rfl
      | some sk => exact (i.separate (credential_key seed i.ca sk h)).elim
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact i.separate
  · intro e he
    change e ∈ (book c).issued at he
    simp only [book, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨rootMem, i.root, i.root, i.readRoot, i.readRoot, i.selfName, i.selfAlg,
        i.selfSig, fun _ => rootMem, ?_⟩
      intro _
      refine ⟨fun _ h => (List.not_mem_nil h).elim, ?_, ?_⟩
      · intro yes
        exact (Bool.false_ne_true (i.notTarget.symm.trans yes)).elim
      · intro _ _ h
        contradiction
    · refine ⟨rootMem, i.root, i.leaf, i.readRoot, i.readLeaf, i.leafName, i.leafAlg,
        i.leafSig, fun h => (h i.endpoint).elim, ?_⟩
      intro _
      refine ⟨?_, fun _ => List.mem_singleton_self _, ?_⟩
      · intro n hn
        cases List.mem_singleton.mp hn
        exact ⟨key seed, i.serviceKey, active issue seed⟩
      · intro _ _ h
        contradiction

end TlsAuthentication.Witness.Site
