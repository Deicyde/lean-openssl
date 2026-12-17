module

public import TlsAuthentication.Witness.Signing
public import TlsAuthentication.Witness.Grid
public import TlsAuthentication.Witness.Relay
import all tls.Config
import all tls.Wire
import all HostComp

/-!
# One service, one slot, independent enrollment and endpoint randomness

The client, interpretation of network programs, algorithms for the service
credential and probability space are fixed. CA issuance and the parts of
the responder that construct and interpret TLS messages are parameters.
Malformed roots yield an empty client store, never a resampled experiment.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext

public abbrev Tape := (Bytes × Bytes) × Bytes
@[expose] public def privateLaw := extend (bytes 64) 96
@[expose] public def law := extend privateLaw (65*256)

public theorem support (ω : Tape) : law.support ω ↔
    (ω.1.1.length = 64 ∧ ω.1.2.length = 96) ∧ ω.2.length = 65*256 := by
  rw [law, extend_support, privateLaw, extend_support, bytes_support]

public theorem seed_law (P : Bytes → Prop) :
    law.probability (fun ω => P ω.1.1) = (bytes 64).probability P :=
  ((product privateLaw (65*256)).2.1 (fun x => P x.1)).trans
    ((product (bytes 64) 96).2.1 P)

@[expose] public def name : Bytes := [101,120,97,109,112,108,101,46,99,111,109] -- example.com
@[expose] public def epoch : Nat := 1767225600

/-- Totalize key generation outside support for the arbitrary-state
credential obligation. At length 64 these are the two 32-byte halves. -/
@[expose] public def half (seed : Bytes) (offset : Nat) : Vector UInt8 32 :=
  Vector.ofFn fun i => seed[offset + i.val]?.getD 0

@[expose] public def secret (seed : Bytes) := (half seed 32).toList

@[expose] public def key (seed : Bytes) : Key :=
  .ed25519 (Spec.Ed25519.publicKey (half seed 32))

public theorem derives (seed : Bytes) : publicKey (secret seed) = some (key seed) := by
  simp [publicKey, secret, seedVector, key]
  apply congrArg Spec.Ed25519.publicKey
  apply Vector.toList_inj.mp
  simp

public theorem credential_key (seed : Bytes) (k : Key) (sk : Bytes)
    (h : credential (secret seed) k = some sk) : key seed = k := by
  unfold credential at h
  rw [derives] at h
  unfold key at h ⊢
  cases k <;> simp at h
  exact congrArg _ h.1

public structure Certificates where
  root : Bytes
  leaf : Bytes

public abbrev Issuer := Vector UInt8 32 → Key → Certificates

@[expose] public def chain (issue : Issuer) (seed : Bytes) :=
  issue (half seed 0) (key seed)

@[expose] public def config (root : Bytes) : Config where
  groups := [NamedGroup.x25519]
  keyShareGroups := [NamedGroup.x25519]
  signatureAlgorithms := [SignatureScheme.ed25519]
  anchors := if (Spec.X509.decode root).isSome then [root] else []
  host := name
  groups_supported := by
    refine ⟨by simp, ?_⟩
    intro g h
    simp only [List.mem_singleton] at h
    subst g
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  keyShareGroups_sublist := ⟨by simp, List.Sublist.refl _⟩
  signatureAlgorithms_supported := by
    refine ⟨by simp, ?_⟩
    intro alg h
    simp only [List.mem_singleton] at h
    subst alg
    simp [supportedSignatureAlgorithms]
  anchors_parse := by
    intro a ha
    split at ha
    · simp only [List.mem_singleton] at ha
      subst a
      assumption
    · contradiction
  host_length := by unfold name; decide +kernel

@[expose] public def grant (seed : Bytes) : Grant :=
  ⟨name, key seed, 0, 0, epoch + 1⟩

@[expose] public def profile (issue : Issuer) (seed : Bytes) : PublicInput :=
  let c := chain issue seed
  ⟨config c.root, epoch, [grant seed], [c.leaf]⟩

@[expose] public def book (c : Certificates) : Authority :=
  ⟨[c.root], [], [⟨c.root, c.root, [], none⟩, ⟨c.root, c.leaf, [name], none⟩]⟩

@[expose] public def enrollment (issue : Issuer) : Enrollment Tape where
  width := 64
  seed := fun ω => ω.1.1
  generate := fun seed => (profile issue seed, book (chain issue seed), credential (secret seed))
  signWidth := 0

public structure State where
  seed : Bytes
  coins : {bs : Bytes // bs.length = 96}
  slot : Service.Slot := {}

public structure Responder where
  select : PublicInput → Service.Slot → Option Service.Draft
  hello : PublicInput → Service.Slot → Service.Draft → Bytes → Bytes → Incoming
  respond : Bytes → Bytes → Service.Slot → Service.Draft → Bytes × History
  exchange : Bytes → Bytes → Bytes → Option (ClientHello × Spec.Tls13.Suite × Bytes)

/-- One direct flight, with no retry. A selected request spends the slot
even on failure. The public selector does not receive any private coins. -/
@[expose] public def receive (issue : Issuer) (r : Responder) (s : State) (sid : Nat)
    (packet : Bytes) : State × Bytes × History :=
  if sid = 0 ∧ s.slot.consumed = false then
    let slot := {s.slot with pending := s.slot.pending ++ packet}
    match r.select (profile issue s.seed) slot with
    | none => ({s with slot}, [], [])
    | some draft => ({s with slot := {consumed := true}}, r.respond (secret s.seed) s.coins.val slot draft)
  else (s, [], [])

@[expose] public def server (issue : Issuer) (r : Responder) : Server State where
  receive := receive issue r
  credential := fun s => credential (secret s.seed)
  publicKey := publicKey
  sign := sign
  ephemeral := fun s _ => s.coins.val
  keyExchange := r.exchange

@[expose] public def plan (issue : Issuer) (r : Responder) : ServicePlan State where
  slots := 1
  signCoins := fun _ _ => []
  profile := fun s => profile issue s.seed
  slot := fun s i => if i = 0 then s.slot else {}
  choose := fun p _ slot => match r.select p slot with
    | none => .buffer
    | some d => .issue d
  hello := r.hello

@[expose] public def initial (x : Bytes × Bytes) : State := ⟨x.1,
  if h : x.2.length = 96 then ⟨x.2, h⟩ else ⟨List.replicate 96 0, by simp⟩, {}⟩

public theorem initial_coins (ω : Tape) (h : law.support ω) :
    (initial ω.1).coins.val = ω.1.2 := by simp [initial, ((support ω).mp h).1.2]

@[expose] public def deployment (issue : Issuer) (r : Responder) : Deployment Tape State where
  address := #v[127,0,0,1]
  limits := Calibration.network
  law := law
  publicInput := fun ω => profile issue ω.1.1
  host := fun ω => gridHost epoch ω.2
  initial := fun ω => initial ω.1
  server := server issue r

variable (issue : Issuer) (r : Responder)

public theorem independent : IndependentCoins (deployment issue r) (plan issue r)
    (enrollment issue) where
  lengths := fun ω _ _ _ => ⟨(initial ω.1).coins.property, rfl⟩
  seedLength := fun ω h => ((support ω).mp h).1.1
  joint := by
    have h := uniform_fst (concat_uniform 64 96) (bytes (65*256))
    refine uniform_congr h ?_
    intro ω hw
    change ω.1.1 ++ ω.1.2 = ω.1.1 ++ (([0] : List Nat).flatMap fun _ => (initial ω.1).coins.val ++ [])
    simp [initial_coins ω hw]
  host := fun tape E => grid_law privateLaw (fun _ => epoch) tape
    (fun x => E x.1 (initial x))

public theorem clock : (deployment issue r).game.Clock :=
  fun ω _ i j => grid_clock epoch ω.2 i j

public theorem hostLaw : (deployment issue r).game.HostLaw :=
  fun tape E => grid_law privateLaw (fun _ => epoch) tape
    (fun x => E (profile issue x.1) (initial x))

public theorem framing : FramingSafe (deployment issue r) :=
  fun ω _ => Framing.standard_size (config (chain issue ω.1.1).root)
    (Nat.le_succ 1) (Nat.le_add_right 1 8)

public theorem active (seed : Bytes) : (profile issue seed).Allows name (key seed) :=
  ⟨grant seed, List.mem_singleton_self _, rfl, rfl, Nat.zero_le _, Nat.lt_succ_self _⟩

/-- The width equations and the probability of delivery are separate obligations. -/
@[expose] public def relay (w : Relay.Widths) (hp : w.publicBits ≤ 2^24)
    (hc : w.hello ≤ 8192) (hr : w.reply ≤ 8192) : (deployment issue r).Attacker :=
  ⟨Relay.program w, Relay.eligible w hp hc hr⟩

end TlsAuthentication.Witness.Site
