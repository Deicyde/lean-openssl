module

public import TlsAuthentication.Witness.ExactDelivery
import all TlsAuthentication.Witness.ExactDelivery
import all TlsAuthentication.Witness.ClientCalls
import all TlsAuthentication.Witness.Site
import all TlsAuthentication.Witness.Progress
import all Implementation
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# Implementation transfer for the unchanged five-round relay

The relay always terminates, including on the reserved server random.
An implementation certificate only needs to cover these actual call lists
to inherit the exact delivery probability. This is separate from covering
all adaptive adversaries in the authentication theorem.
-/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Composition Experiment Spec.TlsConn

attribute [local irreducible] law key credential secret Spec.TlsConn.setup Spec.TlsConn.step

variable {derive : Issuance.Derive}
  (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
local notation "I" => issuer derive
local notation "R" => Direct.responder front
local notation "D" => deployment I R
local notation "A" => Handshake.program derive front

private theorem drain_branch {S : Type} (srv : Server S) (s : S) (p : PublicInput)
    (w : Relay.Widths) (xs : Bytes)
    (pub : (Circuit.initialBits p).length = w.publicBits)
    (cx : xs.length = w.hello) (hx : 2 ≤ w.hello ∧ w.hello ≤ 8192)
    (quiet : (srv.receive s 0 xs).2.1 = []) :
    Branch ((compile srv (Circuit.run p (Relay.program w)
      (Circuit.initialBits p)) s []).plan [])
      [(.connect,.ret (-1)),(.bioRead 65535,.retBytes xs.length xs)] none := by
  rw [Relay.start, compile, Schedule.plan]
  apply Branch.ask
  rw [ite_eq_right (by decide), compile, Schedule.plan]
  apply Branch.ask
  rw [ite_eq_right (by simp [Command.call])]
  obtain ⟨send, pos⟩ := Relay.send_bytes w p xs pub cx hx.1 (by omega)
  unfold Relay.drainedBits at send pos
  rw [send, compile]
  dsimp only
  rw [quiet, Relay.feed_empty w p _ pos, compile, Schedule.plan]
  exact Branch.stop

include apart

public theorem relay_terminates (ω : Tape) (hw : law.support ω) :
    ∃ view, execute (spec (D).address) ((D).game.sample A ω).input = .done view := by
  by_cases reserved : Reserved ω
  · let srv := server I R
    let w := Handshake.widths
    let p := profile I ω.1.1
    have pub : (Circuit.initialBits p).length = w.publicBits :=
      profile_width I (Direct.inventory (ca apart)) (widths derive) 616 _ ((support ω).mp hw).1.1
    obtain ⟨start, init, _⟩ := setup_ok (Direct.plain (ca apart)) ω
    obtain ⟨mid, step, len⟩ := (client_steps apart).first ω hw start init
    let xs := mid.transport.output
    have hx : 2 ≤ w.hello ∧ w.hello ≤ 8192 := by
      exact (by decide : 2 ≤ 191 ∧ 191 ≤ 8192)
    have run := drain_branch srv (initial ω.1) p w xs pub len hx (silent I ω hw reserved xs)
    have read := Bio.drain Handshake.address (gridHost epoch ω.2) 1 mid
      (by intro eq; rw [eq] at len; contradiction) (by omega)
    refine ⟨⟨[(.connect,.ret (-1)),(.bioRead 65535,.retBytes xs.length xs)], none,
      (spec Handshake.address).extractEvents (Bio.emptyOutput mid)⟩,
      execute_iff.mpr ⟨run, run_iff.mpr ⟨start, Bio.emptyOutput mid, init, ?_, rfl⟩⟩⟩
    exact .cons step (.cons read .nil)
  · obtain ⟨view, done, _⟩ := ordinary_delivery apart ω hw reserved
    exact ⟨view, done⟩

variable (v : VerifiedImplementation (deployment (issuer derive) (Direct.responder front)).address)

/-- This is the original implementation proof's domain on just the selected
relay. It does not ask for termination or any property of the implementation. -/
@[expose] public def RelayDomain : Prop :=
  ∀ ω, law.support ω → ∀ view,
    execute (spec (D).address) ((D).game.sample A ω).input = .done view →
    let x := ((D).game.sample A ω).input
    v.assumptions x.config x.host (view.log.map Prod.fst) (view.log.map Prod.snd) view.events

public theorem relay_covered (domain : RelayDomain (derive := derive) v) :
    ∀ ω, law.support ω → Covered v ((D).game.sample A ω).input := by
  intro ω hw
  obtain ⟨view, done⟩ := relay_terminates apart ω hw
  exact ⟨view, done, domain ω hw view done⟩

public theorem implementation_delivery (domain : RelayDomain (derive := derive) v) :
    law.probability (Observed v.impl (fun ω => ((D).game.sample A ω).input) fun ω view =>
      (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered ((D).game.log A ω view) view) =
      1 - 1 / 2^256 := by
  refine (Composition.probability_eq v law _ _ (relay_covered apart v domain)).trans ?_
  exact delivery_probability apart

end TlsAuthentication.Witness.Site.Example
