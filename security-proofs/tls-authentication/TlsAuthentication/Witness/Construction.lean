module

public import TlsAuthentication.Witness.Bounds
public import TlsAuthentication.Witness.Selection
public import TlsAuthentication.Witness.Necessary
public import TlsAuthentication.Witness.Interoperation

/-!
# What is and is not instantiated

`populated` constructs supported inputs with working Ed25519 signatures.
`direct_not_realizable` excludes unfiltered independent Ed25519 enrollment.
`realizable_of_checks` gives a sufficient route to the original existential
for this profile. Its remaining hypotheses include actual computational
security, the deployed CA and TLS responder, and measured success and losses.
No proof of those hypotheses or of unconditional realizability is assumed.
-/
namespace TlsAuthentication.Witness.Site
open Targets Foundations Composition Conditional Spec.TlsConn Spec.Tlsext Calibration
attribute [local irreducible] law bytes key packGrid Game.HostUse secret credential publicKey sign half

variable (issue : Issuer) (r : Responder)

/-- Every requested pair of private tapes and every host grid occur together
with positive weight. On that very draw the named credential can produce an
accepted signature for every message. This tests the real TLS verifier, but
does not claim successful X.509 path validation or a TLS connection. -/
public theorem populated (seed entropy : Bytes) (hs : seed.length = 64)
    (he : entropy.length = 96) (tape : Fin 65 → Fin 256 → UInt8) :
    let d := deployment issue r
    ∃ ω, d.law.support ω ∧ (enrollment issue).seed ω = seed ∧
      d.server.ephemeral (d.initial ω) 0 = entropy ∧
      (∀ i j, d.host ω i.val .randomByte j.val = tape i j) ∧
      (d.publicInput ω).Allows name (key seed) ∧
      d.server.credential (d.initial ω) (key seed) = some (secret seed) ∧
      ∀ msg, ∃ sig, d.server.sign (secret seed) SignatureScheme.ed25519 msg
        ((plan issue r).signCoins (d.initial ω) 0) = some sig ∧ sig.length = 64 ∧
        Spec.TlsClient.verifySignature (key seed) SignatureScheme.ed25519 msg sig = true := by
  obtain ⟨bs, length, reads⟩ : ∃ bs : Bytes, bs.length = 65*256 ∧
      ∀ i j, gridHost epoch bs i.val .randomByte j.val = tape i j :=
    ⟨packGrid tape, packGrid_length tape,
      (grid_iff epoch (packGrid tape) (packGrid_length tape) tape).mpr rfl⟩
  let ω : Tape := ((seed, entropy), bs)
  have hw : law.support ω := by
    apply (support ω).mpr
    exact ⟨⟨hs, he⟩, length⟩
  refine ⟨ω, hw, rfl, initial_coins ω hw, ?_, active issue seed,
    credential_found (derives seed), ?_⟩
  · exact reads
  · intro msg
    obtain ⟨_, sig, _, _, hsigned⟩ := sign_exists (sk := secret seed)
      (by unfold secret; simp) msg
    exact ⟨sig, hsigned, sign_valid (derives seed) hsigned⟩

/-- The actual probability law and local behavior of this site never depend
on any of the following proofs. The numerical targets are sufficient choices,
not claimed to be necessary of other possible witnesses. -/
public structure Checks (v : VerifiedImplementation (deployment issue r).address)
    (w : Relay.Widths) (hp : w.publicBits ≤ 2^24) (hc : w.hello ≤ 8192)
    (hr : w.reply ≤ 8192) : Prop where
  inventory : Nonempty (InventoryFor issue)
  service : ServiceFibers
  roots : RootFibers issue
  selected : SelectedFlight issue r
  capacity : (deployment issue r).game.HostUse
  circuits : Circuits issue r
  games : Primitives (deployment issue r) (plan issue r) (enrollment issue) resources errors
  losses : Losses issue r v
  nonemptyHello : 2 ≤ w.hello
  nonemptyReply : 2 ≤ w.reply
  openings : PublicOpenings issue r w hp hc hr
  successful : minDelivery < law.probability (NormalSuccess issue r w hp hc hr)

variable {issue : Issuer} {r : Responder}
  {v : VerifiedImplementation (deployment issue r).address}
  {w : Relay.Widths} {hp : w.publicBits ≤ 2^24} {hc : w.hello ≤ 8192} {hr : w.reply ≤ 8192}

public theorem instance_of_checks (h : Checks issue r v w hp hc hr) :
    Instance (deployment issue r) (plan issue r) (enrollment issue) v resources errors
      (relay issue r w hp hc hr) := by
  obtain ⟨valid⟩ := h.inventory
  have env := environment issue r valid h.service h.roots h.selected h.capacity h.circuits
  exact ⟨env, h.games, small issue r v h.losses,
    interoperates_of_honest issue r w hp hc hr h.nonemptyHello h.nonemptyReply
      env.server h.openings h.successful⟩

/-- This is a conditional construction. No field of Checks postulates a
peer, an authentication bound or the sought deployment-existence conclusion. -/
public theorem realizable_of_checks (h : Checks issue r v w hp hc hr) :
    Realizable (deployment issue r) (plan issue r) (enrollment issue) v :=
  ⟨resources, errors, relay issue r w hp hc hr, instance_of_checks h⟩

/-- The successful covered reference and implementation run is a consequence
of these checks before any of the six authentication reductions are used. -/
public theorem shared_run_of_checks (h : Checks issue r v w hp hc hr) :
    let d := deployment issue r
    let a := relay issue r w hp hc hr
    ∃ ω view, d.law.support ω ∧
      execute (spec d.address) (d.game.sample a ω).input = .done view ∧
      execute v.impl (d.game.sample a ω).input = .done view ∧
      Covered v (d.game.sample a ω).input ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered (d.game.log a ω view) view ∧
      Fresh (d.publicInput ω) (d.game.log a ω view) :=
  (instance_of_checks h).connect

end TlsAuthentication.Witness.Site
