module

public import TlsAuthentication.Witness.ClientPrefix
import all tls.Messages.HelloChecks
import all tls.Wire
import all Spec

/-!
# Two concrete enrollment branches and arbitrary unused bytes

These are deterministic test inputs for the deployed finite law. Their
private keys are public fixtures. They are unsuitable for a live service.
The computation that checks the fixtures is isolated in the separate
ConcreteAcceptance module. Everything here is proved in the ordinary kernel.
-/

namespace TlsAuthentication.Witness.Site.SampleRun
open Targets Foundations Issuance Handshake
attribute [local irreducible] law key credential secret

/-- Test sequences are deterministic and kept separate for each role. -/
@[expose] public def stream (n offset : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat (i + offset)

@[expose] public def first : Seed := Vector.replicate 32 5
@[expose] public def other : Seed := Vector.replicate 32 6

/-- Exactly the two-key backup used by KeySampling. -/
@[expose] public def derive : Derive := fun s =>
  if conflicts (Spec.Ed25519.publicKey first) (.ed25519 (Spec.Ed25519.publicKey s))
    then other else first

public theorem separated (diff : Spec.Ed25519.publicKey first ≠ Spec.Ed25519.publicKey other)
    (s : Seed) : Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s) :=
  KeySampling.distinct ⟨first, other, diff⟩ s

@[expose] public def ca := Example.issuer derive
@[expose] public def peer := Direct.responder Example.front

/-- The second branch deliberately makes the two original 32-byte halves
identical, exercising the fallback issuer. -/
@[expose] public def seed (collision : Bool) : Bytes :=
  stream 32 1 ++ stream 32 (if collision then 1 else 73)

@[expose] public def coins (collision : Bool) : Bytes :=
  stream 64 (if collision then 45 else 111)

@[expose] public def entropy (collision : Bool) : Bytes :=
  stream 48 (if collision then 8 else 184)

@[expose] public def tape (collision : Bool) (spare tail : Bytes) : Tape :=
  ((seed collision, coins collision ++ spare), entropy collision ++ tail)

@[expose] public def sample (collision : Bool) : Tape :=
  tape collision (List.replicate 32 0) (List.replicate 16592 0)

public theorem supported (c : Bool) {spare tail : Bytes}
    (hs : spare.length = 32) (ht : tail.length = 16592) :
    law.support (tape c spare tail) := by
  apply (support _).mpr
  simp only [tape, seed, coins, entropy, stream, List.length_append, List.length_map,
    List.length_range, hs, ht]
  decide

private theorem take_head {α : Type} (xs ys : List α) {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by subst n; simp

private theorem random (c : Bool) (xs : Bytes) :
    (coins c ++ xs).take 32 = (coins c).take 32 := by
  rw [List.take_append_of_le_length (by simp [coins,stream])]

private theorem scalar (c : Bool) (xs : Bytes) :
    ((coins c ++ xs).drop 32).take 32 = (coins c).drop 32 := by
  rw [List.drop_append_of_le_length (by simp [coins,stream])]
  exact take_head _ _ (by simp [coins,stream])

public theorem ordinary (c : Bool) (spare tail : Bytes) : ¬ Reserved (tape c spare tail) := by
  change (coins c ++ spare).take 32 ≠ Spec.TlsClient.helloRetryRequestRandom.toList
  rw [random]
  cases c <;> decide +kernel

/-- A successful check on one representative extends to every replacement
of the last 32 service bytes and last 16,592 host bytes. -/
public theorem extend (c : Bool) (ok : check ca Example.front (sample c) = true)
    (spare tail : Bytes) (hs : spare.length = 32) :
    Accepted ca Example.front (tape c spare tail) := by
  have accepted := sound ok
  let zero := List.replicate 32 (0 : UInt8)
  have coinLen : (coins c ++ zero).length = 96 := by simp [coins,stream,zero]
  have coinLen' : (coins c ++ spare).length = 96 := by simp [coins,stream,hs]
  have switched := server_tail coinLen coinLen' ((random c zero).trans (random c spare).symm)
    ((scalar c zero).trans (scalar c spare).symm) accepted
  have fixed : (entropy c).length = 48 := by simp [entropy,stream]
  exact host_tail ((take_head _ _ fixed).trans (take_head _ _ fixed).symm) switched

/-- These are computational facts for the two concrete executions.
There is no predicate over other runs and no cryptographic game bound. -/
@[expose] public def certificate : Bool :=
  decide (Spec.Ed25519.publicKey first ≠ Spec.Ed25519.publicKey other) &&
  decide (Spec.Ed25519.publicKey (half (seed false) 0) ≠
    Spec.Ed25519.publicKey (half (seed false) 32)) &&
  check ca Example.front (sample false) && check ca Example.front (sample true)

public theorem facts (verified : certificate = true) :
    (∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s)) ∧
    (Spec.Ed25519.publicKey (half (seed false) 0) ≠ Spec.Ed25519.publicKey (half (seed false) 32)) ∧
    ∀ c, check ca Example.front (sample c) = true := by
  simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at verified
  obtain ⟨⟨⟨diff, noncollision⟩, a⟩, b⟩ := verified
  exact ⟨separated diff, noncollision, by intro c; cases c <;> assumption⟩

/-- The two inputs exercise both branches of the original issuer. -/
public theorem branches (verified : certificate = true) :
    let main := candidate Example.templates id
    let backup := candidate Example.templates derive
    selectCandidate main backup (half (seed false) 0) (key (seed false)) = main ∧
    selectCandidate main backup (half (seed true) 0) (key (seed true)) = backup := by
  have apart := (facts verified).2.1
  have same : half (seed true) 0 = half (seed true) 32 := by
    apply Vector.toList_inj.mp
    decide +kernel
  constructor
  · apply ite_eq_right
    intro h
    unfold key at h
    exact apart (Spec.Keys.PublicKey.ed25519.inj ((conflicts_iff _ _).mp h)).symm
  · apply ite_eq_left
    apply (conflicts_iff _ _).mpr
    unfold key
    rw [← same]
    rfl

public theorem accepted_family (verified : certificate = true)
    (c : Bool) (spare tail : Bytes) (hs : spare.length = 32) (ht : tail.length = 16592) :
    let ω := tape c spare tail
    law.support ω ∧ ¬ Reserved ω ∧ Accepted ca Example.front ω ∧
      Raw (deployment ca peer) (program derive Example.front) ω := by
  have hw := supported c hs ht
  obtain ⟨apart,_,good⟩ := facts verified
  have ok := extend c (good c) spare tail hs
  exact ⟨hw,ordinary _ _ _,ok,delivered apart hw ok⟩

public theorem positive (verified : certificate = true) :
    0 < law.probability (Raw (deployment ca peer) (program derive Example.front)) := by
  obtain ⟨apart,_,good⟩ := facts verified
  have hw : law.support (sample false) := supported false List.length_replicate List.length_replicate
  exact positive_delivery apart hw (sound (good false))

end TlsAuthentication.Witness.Site.SampleRun
