module

public import TlsAuthentication.Witness.UniformCapacityInput
import all TlsAuthentication.Witness.UniformCapacityInput
import all TlsAuthentication.Witness.UniformCapacityEffect
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.UniformCapacityFrames
import all TlsAuthentication.Witness.UniformCapacityProgram
import all TlsAuthentication.Witness.SetupMeter
import all TlsAuthentication.Witness.HostUse
import all TlsAuthentication.Witness.Grid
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

/-! # Every connect branch preserves the suspended program and needs no host entropy -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

variable {α β : Type} {s : Client} {P : α → Client → Prop}

private theorem Silent.get {f : Client → Op α} (h : Silent (f s) s P) :
    Silent ((get : Op Client) >>= f) s P := h

private theorem Silent.next {p : Op α} {f : α → Op β} {Q : β → Client → Prop}
    {a : α} {t : Client} (step : (p env).run s = Pure.pure (a,t))
    (rest : Silent (f a) t Q) : Silent (p >>= f) s Q := by
  refine Silent.bind (P := fun x u => a = x ∧ t = u) (Silent.done step ⟨rfl,rfl⟩) ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact rest

private theorem fatal (e : Failure) (s : Client) :
    Silent (sendFatalAlert e) s (fun _ _ => True) := by
  unfold sendFatalAlert
  cases e with
  | silent => exact Silent.pure trivial
  | alert desc ver =>
    apply Silent.get
    split
    · exact Silent.pure trivial
    let pair := match appendRecord ContentType.alert ver s [2,desc] with
      | some t => (true,t)
      | none => (false,s)
    refine Silent.next (a := pair.1) (t := pair.2) ?_ ?_
    · change (pure pair : PartialComp _) = _
      rw [Prod.eta]
    · split <;> exact Silent.pure trivial

private theorem fail (e : Failure) (s : Client) :
    Silent (failConnection e) s (fun _ t => Ready t) := by
  unfold failConnection
  apply Silent.get
  split
  · rename_i eq
    apply Silent.pure
    unfold Ready
    rw [eq]
    trivial
  apply Silent.bind (fatal e s)
  intro a t _
  exact Silent.done (a := ()) (t := {t with stage := .failed,status.error := true, events := t.events ++ [Event.failed a]}) rfl trivial

private def Returns (body : CallOp α) : Prop :=
  ∀ s, Ready s → Silent body.run s (fun _ t => Ready t)

private theorem Returns.bind {p : CallOp α} {f : α → CallOp β} (h : Returns p)
    (rest : ∀ a, Returns (f a)) : Returns (p >>= f) := by
  intro s hs
  change Silent (p.run >>= fun a => match a with
    | some x => (f x).run
    | none => pure none) s _
  apply Silent.bind (h s hs)
  rintro (_ | a) t ht
  · exact Silent.pure ht
  · exact rest a t ht

private theorem attempt_ok : Returns (attempt continueHandshake) := by
  intro s hs
  unfold attempt OptionT.run
  apply Silent.bind (continue_ s hs)
  rintro (e | a) t ht
  · exact Silent.bind (fail e t) fun _ _ ok => Silent.pure ok
  · exact Silent.pure (ht a rfl)

private theorem Returns.get : Returns (get : CallOp Client) :=
  fun s h => Silent.done (a := some s) (t := s) rfl h

private theorem complete : Returns completeHandshake := by
  unfold completeHandshake
  apply Returns.bind attempt_ok
  intro _
  apply Returns.bind Returns.get
  intro t s hs
  unfold guard
  split
  · exact Silent.pure hs
  · exact Silent.pure hs

private theorem connect_ok : Returns connect := by
  unfold connect
  apply Returns.bind Returns.get
  intro s
  split
  · exact fun _ h => Silent.pure h
  apply Returns.bind
  · intro t ht
    exact Silent.done (a := some ()) (t := {t with status.wantRead := false}) rfl ht
  intro _
  exact Returns.bind complete (fun _ _ h => Silent.pure h)

private theorem execute_connect (s : Client) (ok : Ready s) :
    Silent (Spec.TlsConn.execute .connect) s (fun _ t => Ready t) := by
  rw [Spec.TlsConn.execute,runCall]
  apply Silent.get
  let failed : Bool := s.stage matches .failed
  let t := {s with status.error := failed}
  refine Silent.next (a := ()) (t := t) rfl ?_
  split
  · exact Silent.pure ok
  · exact Silent.bind (connect_ok t ok) (fun _ _ kept => Silent.pure kept)

end TlsAuthentication.Witness.Site.Capacity
