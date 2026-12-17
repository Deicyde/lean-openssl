module

public import TlsAuthentication.Witness.Issuance
import all TlsAuthentication.Witness.Selection

/-!
# Counting primary and collision-selected Ed25519 keys

The preimage bound below is a separate mathematical hypothesis. This module
does not prove it or infer it from a computational security game.

The backup example only witnesses separation and the marginal key counts.
An issuer with a publicly specified fixed private seed would have a disclosed
signing key. It is unsuitable for production. Neither CA integrity nor secrecy
of such seeds is a consequence of the counting argument.
-/

namespace TlsAuthentication.Witness.Site.KeySampling
open Targets Foundations Composition Issuance
attribute [local irreducible] key secret credential bytes law

/-- A deterministic cover for every fiber of the actual Ed25519 derivation.
There is no restriction on which public encodings can be requested. -/
@[expose] public def PreimageBound : Prop :=
  ∀ pk : Seed, ∃ xs : List Seed, xs.length ≤ 2^127 ∧
    ∀ s, Spec.Ed25519.publicKey s = pk → s ∈ xs

private theorem key_cover (bound : PreimageBound) (k : Key) :
    ∃ xs : List Seed, xs.length ≤ 2^127 ∧
      ∀ s, Spec.Keys.PublicKey.ed25519 (Spec.Ed25519.publicKey s) = k → s ∈ xs := by
  cases k <;> try exact ⟨[], Nat.zero_le _, fun _ eq => by contradiction⟩
  rename_i pk
  obtain ⟨xs, len, mem⟩ := bound pk
  exact ⟨xs, len, fun s eq => mem s (Spec.Keys.PublicKey.ed25519.inj eq)⟩

private theorem vectorize (bs : Bytes) (h : bs.length = 32) : (seedVector bs h).toList = bs := by
  simp [seedVector]

public theorem service (bound : PreimageBound) : ServiceFibers := by
  intro k
  obtain ⟨xs,len,mem⟩ := key_cover bound k
  refine ⟨xs.map Vector.toList, by rw [List.length_map]; omega, ?_⟩
  intro sk h e
  unfold publicKey at e
  rw [dite_eq_left h] at e
  exact List.mem_map.mpr ⟨seedVector sk h, mem _ (Option.some.inj e), vectorize sk h⟩

/-- Two fixed seeds with distinct public keys. This is an existence witness
for collision handling, not a proposed private-key management scheme. -/
public structure Backups where
  first : Seed
  second : Seed
  apart : Spec.Ed25519.publicKey first ≠ Spec.Ed25519.publicKey second

/-- The bound rules out a constant public key, without evaluating any curve
operation or assuming the existence of two distinct encodings separately. -/
public theorem exists_backups (bound : PreimageBound) : Nonempty Backups := by
  apply Classical.byContradiction
  intro same
  let s : Seed := Vector.replicate 32 0
  let k := Spec.Keys.PublicKey.ed25519 (Spec.Ed25519.publicKey s)
  have constant (v : Seed) : Spec.Ed25519.publicKey v = Spec.Ed25519.publicKey s :=
    Classical.byContradiction (fun ne => same ⟨⟨v,s,ne⟩⟩)
  have full : (bytes 32).probability (fun bs => publicKey bs = some k) = 1 := by
    rw [← (bytes 32).probability_true]
    apply Law.probability_congr
    intro bs hw
    have h := (bytes_support _ _).mp hw
    unfold publicKey
    rw [dite_eq_left h, constant (seedVector bs h)]
    exact iff_true_intro rfl
  have tiny := small_fiber32 (fun bs => publicKey bs = some k) (service bound k)
  rw [full] at tiny
  exact Rat.not_lt.mpr tiny (by unfold keyMassLimit; decide +kernel)

/-- The backup candidate's private seed can be highly concentrated. The
network does not use this candidate until the primary and service collide. -/
@[expose] public def backup (pair : Backups) : Derive := fun s =>
  if conflicts (Spec.Ed25519.publicKey pair.first) (.ed25519 (Spec.Ed25519.publicKey s))
    then pair.second else pair.first

public theorem distinct (pair : Backups) (s : Seed) :
    Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (backup pair s) := by
  unfold backup
  split
  · rename_i yes
    have eq := Spec.Keys.PublicKey.ed25519.inj ((conflicts_iff _ _).mp yes)
    exact fun h => pair.apart (eq.symm.trans h)
  · rename_i no
    exact fun eq => no ((conflicts_iff _ _).mpr (congrArg Spec.Keys.PublicKey.ed25519 eq))


private theorem all_vectors :
    ∃ vs : List Seed, vs.length = 2^256 ∧ ∀ s : Seed, s ∈ vs := by
  obtain ⟨xs,len,mem⟩ := all_tails 32
  let vec := fun bs : Bytes => if h : bs.length = 32 then seedVector bs h else Vector.replicate 32 0
  refine ⟨xs.map vec, by rw [List.length_map, len], ?_⟩
  intro s
  refine List.mem_map.mpr ⟨s.toList, mem s.toList Vector.length_toList, ?_⟩
  apply Vector.toList_inj.mp
  unfold vec
  rw [dite_eq_left Vector.length_toList, vectorize]

private theorem row_count (rows : Seed → List Bytes) (vs : List Seed)
    (bound : ∀ s, (rows s).length ≤ 2^127) :
    (vs.flatMap rows).length ≤ vs.length * 2^127 := by
  induction vs with
  | nil => simp
  | cons s vs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (bound s)

private theorem reassemble (seed : Bytes) (len : seed.length = 64) :
    (half seed 0).toList ++ (half seed 32).toList = seed := by
  have h := secret_drop seed len
  unfold secret at h
  rw [half_take seed len, h, List.take_append_drop]

/-- Even counting every collision against every requested CA key, the
exceptional set uses at most half of the available full-seed cover. -/
public theorem collisions (bound : PreimageBound) :
    ∃ xs : List Bytes, xs.length ≤ 2^383 ∧ ∀ seed : Bytes, seed.length = 64 →
      Spec.Ed25519.publicKey (half seed 32) = Spec.Ed25519.publicKey (half seed 0) →
      seed ∈ xs := by
  classical
  obtain ⟨vs,len,mem⟩ := all_vectors
  let same := fun s => Classical.choose (bound (Spec.Ed25519.publicKey s))
  have prop (s : Seed) : (same s).length ≤ 2^127 ∧ ∀ t,
      Spec.Ed25519.publicKey t = Spec.Ed25519.publicKey s → t ∈ same s :=
    Classical.choose_spec (bound (Spec.Ed25519.publicKey s))
  let rows := fun s : Seed => (same s).map fun t => s.toList ++ t.toList
  refine ⟨vs.flatMap rows, ?_, ?_⟩
  · have h := row_count rows vs (fun s => by simpa only [rows,List.length_map] using (prop s).1)
    rw [len] at h
    exact Nat.le_trans h (by decide +kernel)
  · intro seed hs eq
    exact List.mem_flatMap.mpr ⟨half seed 0, mem _, List.mem_map.mpr
      ⟨half seed 32, (prop _).2 _ eq, reassemble seed hs⟩⟩

/-- With no restriction on the second half, the primary-key preimage has
the same upper bound as the collision set. -/
private theorem primary_cover (bound : PreimageBound) (k : Key) :
    ∃ xs : List Bytes, xs.length ≤ 2^383 ∧ ∀ seed : Bytes, seed.length = 64 →
      Spec.Keys.PublicKey.ed25519 (Spec.Ed25519.publicKey (half seed 0)) = k → seed ∈ xs := by
  obtain ⟨vs,len,mem⟩ := all_vectors
  obtain ⟨pre,small,cover⟩ := key_cover bound k
  let rows := fun t : Seed => pre.map fun s => s.toList ++ t.toList
  refine ⟨vs.flatMap rows, ?_, ?_⟩
  · have h := row_count rows vs (fun _ => by simpa only [rows,List.length_map] using small)
    rw [len] at h
    exact Nat.le_trans h (by decide +kernel)
  · intro seed hs eq
    exact List.mem_flatMap.mpr ⟨half seed 32, mem _, List.mem_map.mpr
      ⟨half seed 0, cover _ eq, reassemble seed hs⟩⟩


/-- Any backup distribution works for this marginal bound. The private and
public keys of the backup may depend arbitrarily on the first half. There
is no dispersion hypothesis on the backup. -/
public theorem roots_of_primary (bound : PreimageBound) {a b : Candidate}
    (primary : ∀ s, a.ca s = Spec.Ed25519.publicKey s)
    (apart : ∀ s, a.ca s ≠ b.ca s) (ha : a.Binds) (hb : b.Binds) :
    RootFibers (selectIssuer a b) := by
  intro k
  obtain ⟨xs,len,pre⟩ := primary_cover bound k
  obtain ⟨ys,size,clash⟩ := collisions bound
  refine ⟨xs ++ ys, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add len size) (by decide +kernel)
  · rintro seed hs ⟨root,dec,pub⟩
    obtain ⟨other,parsed,kb⟩ := select_binding apart ha hb (half seed 0) (key seed)
    have same := Option.some.inj (parsed.symm.trans dec)
    subst other
    have eq := Option.some.inj (kb.symm.trans pub)
    unfold selectCandidate at eq
    split at eq
    · rename_i collide
      have hit := (conflicts_iff _ _).mp collide
      rw [primary] at hit
      unfold key at hit
      exact List.mem_append_right _ (clash seed hs (Spec.Keys.PublicKey.ed25519.inj hit))
    · unfold Candidate.rootKey at eq
      rw [primary] at eq
      exact List.mem_append_left _ (pre seed hs eq)

/-- An instantiation of the counting lemma with signed, decoded certificates.
No assumption on how often a backup seed has any particular value is needed. -/
public theorem roots (bound : PreimageBound) (pair : Backups) (t u : Templates)
    (a : Checks t id) (b : Checks u (backup pair)) :
    RootFibers (selectIssuer (candidate t id) (candidate u (backup pair))) :=
  roots_of_primary bound (a := candidate t id) (b := candidate u (backup pair))
    (fun _ => rfl) (distinct pair) (binds t id a) (binds u (backup pair) b)

end TlsAuthentication.Witness.Site.KeySampling
