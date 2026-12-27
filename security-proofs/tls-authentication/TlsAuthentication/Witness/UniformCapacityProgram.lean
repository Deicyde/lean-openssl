module

public import TlsAuthentication.Witness.UniformCapacityFrames
import all TlsAuthentication.Witness.UniformCapacityFrames
import all TlsAuthentication.Witness.UniformCapacityEffect
import all TlsAuthentication.Witness.DriverActions
import all tls.Connection
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Input
import all tls.Alerts
import all tls.Wire
import all tls.Random
import all Spec
import all HostComp
import all Partial
import all Init.Data.Range.Basic
import Init.Data.Range.Lemmas

/-! # Interpreting the protocol between two suspended receives -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

/-- One action of the pure protocol tree at the site's fixed time. A
successful request must use only the generator's current state. -/
@[expose] public def Advance (g : Rng) :
    (op : ClientAction) → (op.Result → Rng → Prop) → Prop
  | .draw source n, f => ∃ bytes h,
      (g.draw env source n).run = .pure (some (bytes,h)) ∧ f bytes h
  | .now, f => f env.now g
  | .send _, f => f () g
  | .sendChangeCipherSpec, f => f () g
  | .setReadKeys _, f => f () g
  | .setWriteKeys _, f => f () g
  | .updateReadKeys _, f => f () g

/-- Sufficient condition on the protocol alone. This includes all input
messages, whether they can arrive on the wire or not. Failures and explicit
divergence end a branch, preserving every preceding request obligation. -/
@[expose] public def Program {α : Type} (Q : α → Rng → Prop) : ClientComp α → Rng → Prop
  | .pure a, g => Q a g
  | .action op k, g => Advance g op (fun x h => Program Q (k x) h)
  | .awaitMessage _ k, g => ∀ m, Program Q (k m) g
  | .abort _, _ | .loops, _ => True

/-- There is no requirement on a protocol's final generator state. -/
@[expose] public def Safe (p : ClientComp Unit) (g : Rng) :=
  Program (fun _ _ => True) p g

private def Ready (s : Client) : Prop :=
  match s.stage with
  | .start => Safe (handshake s.cfg) s.rng
  | .handshake r => ∀ m, Safe (r.resume m) s.rng
  | .failed | .connected => True

private theorem Same.ready {s t : Client} (h : Same s t) (ok : Ready s) : Ready t := by
  unfold Ready
  rw [h.1,h.2.1,h.2.2]
  exact ok

private theorem Frame.ready {α : Type} {p : AlertOp α} (h : Frame p) : Holds Ready p :=
  fun s hs => (h s).weaken fun _ _ f => f.ready hs

private theorem advance {op : ClientAction} {s : Client} {Q : op.Result → Rng → Prop}
    (h : Advance s.rng op Q) : Done (runAction op) s (fun a t => Q a t.rng) := by
  cases op <;> rw [Advance] at h <;> rw [runAction]
  case send ms =>
    apply (send ms s).weaken
    rintro ⟨⟩ t same
    rw [same.1]
    exact h
  case sendChangeCipherSpec =>
    apply (ccs s).weaken
    rintro ⟨⟩ t same
    rw [same.1]
    exact h
  case setReadKeys secret =>
    exact Done.step (a := ()) (t := {s with records.readKeys := some {secret}, records.emptyRecords := 0}) rfl h
  case setWriteKeys secret =>
    exact Done.step (a := ()) (t := {s with records.writeKeys := some {secret}}) rfl h
  case updateReadKeys response =>
    apply (update response s).weaken
    rintro ⟨⟩ t same
    rw [same.1]
    exact h
  case draw source count =>
    obtain ⟨bs,g,drawn,next⟩ := h
    have step : Driver.Effect (Driver.action (.draw source count)) s bs {s with rng := g} := by
      rw [Driver.action,runAction]
      refine Driver.Effect.bind Driver.Effect.get ?_
      refine Driver.Effect.bind (a := env) (m := s) (by rfl) ?_
      rw [drawn]
      rfl
    exact Done.step (a := bs) (t := {s with rng := g}) step next
  case now => exact Done.step (a := env.now) (t := s) rfl h

private theorem segment {s : Client} {p : ClientComp Unit} (h : Safe p s.rng) :
    Done (runUntilReceive p) s (fun _ t => Ready t) := by
  unfold Safe at h
  induction p generalizing s with
  | pure x =>
    cases x
    rw [runUntilReceive]
    exact Done.step (a := ()) (t := {s with stage := .connected}) rfl trivial
  | abort e => rw [runUntilReceive]; exact Done.throw _
  | loops =>
    rw [runUntilReceive]
    exact ⟨.loops,rfl,by intro a t contra; cases contra⟩
  | awaitMessage types k _ =>
    rw [Program] at h
    rw [runUntilReceive]
    exact Done.step (a := ()) (t := {s with stage := .handshake ⟨types,k⟩}) rfl h
  | action op k ih =>
    rw [Program] at h
    rw [runUntilReceive]
    exact Done.bind (advance h) (fun a _ ha => ih a ha)

private theorem restart {s : Client} {p : ClientComp Unit} (h : Safe p s.rng) :
    Done (resume p) s (fun _ t => Ready t) := by
  unfold resume
  apply Done.get
  unfold Done
  change Silent (ExceptT.tryCatch _ _).run _ _
  unfold ExceptT.tryCatch ExceptT.run
  apply Silent.bind (segment h)
  rintro (e | a) t kept
  · apply Silent.done (a := Except.error e) (t := {t with rng := s.rng}) rfl
    intro a contra
    cases contra
  · exact Silent.pure kept

private theorem post (g : Rng) (m : Incoming) : Safe (postHandshake.resume m) g := by
  unfold postHandshake
  dsimp only
  split
  · cases readNewSessionTicket m <;> exact trivial
  · unfold Incoming.requireEndOfRecord
    split <;> cases readKeyUpdate m <;> exact trivial

end TlsAuthentication.Witness.Site.Capacity
