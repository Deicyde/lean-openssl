module

public import TlsAuthentication.Witness.Certificates
public import TlsAuthentication.Witness.Separation

/-!
# Deterministic selection of a noncolliding issuer

One public-key comparison chooses which of two issuers is called. The two
advertised Ed25519 keys must differ for each CA seed. No randomness is
resampled, even on a collision. Binding the advertised keys to decoded roots
and bounding the fibers of the two key functions remain separate obligations.
-/
namespace TlsAuthentication.Witness.Site
open Targets Foundations

attribute [local irreducible] key

/-- The CA public key depends only on the first half of enrollment randomness.
Issuance also sees the service public key, as in the deployment. -/
public structure Candidate where
  ca : Vector UInt8 32 → Vector UInt8 32
  issue : Issuer

@[expose] public def Candidate.rootKey (a : Candidate) (s : Vector UInt8 32) : Key :=
  .ed25519 (a.ca s)

/-- Compare the public bytes without requiring decidable equality on every
public-key representation supported by X.509. -/
@[expose] public def compareKey (ca : Vector UInt8 32) : Key → Bool
  | .ed25519 k => decide (k = ca)
  | _ => false

/-- Keep kernel conversion from trying to normalize the whole Ed25519
derivation when checking two definitional presentations of the same field.
The subtype certifies the precise Boolean result for every input. -/
public opaque checkedComparison (ca : Vector UInt8 32) (service : Key) :
    {b : Bool // b = compareKey ca service} := ⟨_, rfl⟩

@[expose] public def conflicts (ca : Vector UInt8 32) (service : Key) : Bool :=
  (checkedComparison ca service).val

public theorem conflicts_iff (ca : Vector UInt8 32) (service : Key) :
    conflicts ca service = true ↔ service = .ed25519 ca := by
  rw [conflicts, (checkedComparison ca service).property]
  cases service <;> simp [compareKey]

variable {a b : Candidate}

@[expose] public def selectCandidate (a b : Candidate) (s : Vector UInt8 32)
    (service : Key) : Candidate :=
  if conflicts (a.ca s) service then b else a

@[expose] public def selectIssuer (a b : Candidate) : Issuer :=
  fun s service => (selectCandidate a b s service).issue s service

public theorem select_collision (a b : Candidate) (s : Vector UInt8 32) :
    selectIssuer a b s (a.rootKey s) = b.issue s (a.rootKey s) := by
  unfold selectIssuer selectCandidate
  rw [ite_eq_left ((conflicts_iff (a.ca s) (a.rootKey s)).mpr rfl)]

public theorem select_first (a b : Candidate) (s : Vector UInt8 32) (service : Key)
    (apart : service ≠ a.rootKey s) :
    selectIssuer a b s service = a.issue s service := by
  unfold selectIssuer selectCandidate
  rw [ite_eq_right (fun h => apart ((conflicts_iff _ _).mp h))]

/-- This part of separation is independent of certificate encoding or signing. -/
public theorem select_candidate_separates (distinct : ∀ s, a.ca s ≠ b.ca s)
    (s : Vector UInt8 32) (service : Key) :
    service ≠ (selectCandidate a b s service).rootKey s := by
  unfold selectCandidate
  split
  · rename_i h
    intro eq
    exact distinct s (Spec.Keys.PublicKey.ed25519.inj (((conflicts_iff _ _).mp h).symm.trans eq))
  · rename_i h
    exact fun eq => h ((conflicts_iff _ _).mpr eq)

/-- A candidate only needs to supply a decodable root for noncolliding
requests. This says nothing about signature checks or client acceptance. -/
@[expose] public def Candidate.Binds (a : Candidate) : Prop :=
  ∀ s service, service ≠ a.rootKey s →
    ∃ root, Spec.X509.decode (a.issue s service).root = some root ∧
      Authority.keyOf root = some (a.rootKey s)

public theorem select_binding (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.Binds) (hb : b.Binds) (s : Vector UInt8 32) (service : Key) :
    ∃ root, Spec.X509.decode (selectIssuer a b s service).root = some root ∧
      Authority.keyOf root = some ((selectCandidate a b s service).rootKey s) := by
  have h : (selectCandidate a b s service).Binds := by
    unfold selectCandidate
    split
    · exact hb
    · exact ha
  exact h s service (select_candidate_separates distinct s service)

private theorem binding_separates (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.Binds) (hb : b.Binds) (s : Vector UInt8 32) (service : Key) :
    ∃ root ca, Spec.X509.decode (selectIssuer a b s service).root = some root ∧
      Authority.keyOf root = some ca ∧ service ≠ ca := by
  obtain ⟨root, dec, pub⟩ := select_binding distinct ha hb s service
  exact ⟨root, (selectCandidate a b s service).rootKey s, dec, pub,
    select_candidate_separates distinct s service⟩

/-- The necessary separation conclusion from `root_separates` holds for this
issuer even on equal halves. This does not claim all of TrustPolicy. -/
public theorem select_separates (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.Binds) (hb : b.Binds) (seed : Bytes) :
    ∃ root ca, Spec.X509.decode (chain (selectIssuer a b) seed).root = some root ∧
      Authority.keyOf root = some ca ∧ key seed ≠ ca := by
  unfold chain
  exact binding_separates distinct ha hb (half seed 0) (key seed)

/-- Reserve one bit of slack per candidate before taking their union. -/
@[expose] public def Candidate.Fibers (a : Candidate) : Prop :=
  ∀ k : Key, ∃ xs : List (Vector UInt8 32), xs.length ≤ 2^127 ∧
    ∀ s, a.rootKey s = k → s ∈ xs

private theorem all_tails (n : Nat) :
    ∃ xs : List Bytes, xs.length = 256^n ∧
      ∀ s : Bytes, s.length = n → s ∈ xs := by
  induction n with
  | zero =>
    refine ⟨[[]], rfl, fun s len => ?_⟩
    exact List.mem_singleton.mpr (List.eq_nil_of_length_eq_zero len)
  | succ n ih =>
    obtain ⟨xs, len, cover⟩ := ih
    refine ⟨(List.finRange 256).flatMap fun i => xs.map fun tail => toByte i :: tail, ?_, ?_⟩
    · simp only [List.length_flatMap, List.length_map, len, List.map_const',
        List.sum_replicate_nat, List.length_finRange]
      rw [Nat.pow_succ, Nat.mul_comm]
    · rintro (_ | ⟨byte, tail⟩) h
      · contradiction
      · exact List.mem_flatMap.mpr ⟨⟨byte.toNat, byte.toNat_lt⟩, List.mem_finRange _,
          List.mem_map.mpr ⟨tail, cover tail (Nat.succ.inj h),
            congrArg (· :: tail) (UInt8.ofNatLT_toNat byte)⟩⟩

public theorem half_take (seed : Bytes) (len : seed.length = 64) :
    (half seed 0).toList = seed.take 32 := by
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  have lt : i < seed.length := by simp [List.length_take] at hj; omega
  simp [half, List.getElem?_eq_getElem lt]

/-- Lift a bound on prefixes to a cover of full seeds. The service key and
collision test may depend arbitrarily on the remaining 256 bits. -/
public theorem prefix_cover (xs : List (Vector UInt8 32)) (bound : xs.length ≤ 2^128) :
    ∃ ys : List Bytes, ys.length ≤ 2^384 ∧
      ∀ seed : Bytes, seed.length = 64 → half seed 0 ∈ xs → seed ∈ ys := by
  obtain ⟨tails, len, cover⟩ := all_tails 32
  refine ⟨xs.flatMap fun s => tails.map fun t => s.toList ++ t, ?_, ?_⟩
  · simp only [List.length_flatMap, List.length_map, len, List.map_const',
      List.sum_replicate_nat]
    exact Nat.le_trans (Nat.mul_le_mul_right _ bound) (by decide +kernel)
  · intro seed hs mem
    refine List.mem_flatMap.mpr ⟨half seed 0, mem, List.mem_map.mpr
      ⟨seed.drop 32, cover _ (by rw [List.length_drop, hs]), ?_⟩⟩
    rw [half_take seed hs, List.take_append_drop]

/-- Uniform enrollment remains dispersed after deterministic selection. A
fixed decoded key must occur in one of the two candidate preimage lists. -/
public theorem select_root_fibers (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.Binds) (hb : b.Binds) (fa : a.Fibers) (fb : b.Fibers) :
    RootFibers (selectIssuer a b) := by
  intro k
  obtain ⟨xs, lx, memA⟩ := fa k
  obtain ⟨ys, ly, memB⟩ := fb k
  have bound : (xs ++ ys).length ≤ 2^128 := by
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add lx ly) (by decide +kernel)
  obtain ⟨zs, size, full⟩ := prefix_cover (xs ++ ys) bound
  refine ⟨zs, size, ?_⟩
  rintro seed hs ⟨root, dec, pub⟩
  apply full seed hs
  obtain ⟨known, read, boundKey⟩ := select_binding distinct ha hb (half seed 0) (key seed)
  have same := Option.some.inj (read.symm.trans dec)
  subst known
  have eq := Option.some.inj (boundKey.symm.trans pub)
  unfold selectCandidate at eq
  split at eq
  · exact List.mem_append_right _ (memB _ eq)
  · exact List.mem_append_left _ (memA _ eq)

/-- Each branch need only meet the full inventory checks on supported
requests where its key differs from the actual service key. -/
public abbrev Candidate.InventoryWhenApart (a : Candidate) :=
  ∀ seed : Bytes, seed.length = 64 → key seed ≠ a.rootKey (half seed 0) →
    Inventory (chain a.issue seed) (key seed)

@[expose] public def select_inventory (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.InventoryWhenApart) (hb : b.InventoryWhenApart) :
    InventoryFor (selectIssuer a b) := by
  intro seed hs
  have valid : (selectCandidate a b (half seed 0) (key seed)).InventoryWhenApart := by
    unfold selectCandidate
    split
    · exact hb
    · exact ha
  have inv := valid seed hs (select_candidate_separates distinct (half seed 0) (key seed))
  unfold chain at inv ⊢
  unfold selectIssuer
  exact inv

/-- Apply the existing enrollment theorem to the selected issuer. -/
public theorem select_randomized (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.Binds) (hb : b.Binds) (fa : a.Fibers) (fb : b.Fibers)
    (service : ServiceFibers) (r : Responder) :
    RandomizedEnrollment (deployment (selectIssuer a b) r) (enrollment (selectIssuer a b)) :=
  randomized _ r service (select_root_fibers distinct ha hb fa fb)

end TlsAuthentication.Witness.Site
