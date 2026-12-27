module

public import TlsAuthentication.Witness.UniformCapacityEffect
import all TlsAuthentication.Witness.UniformCapacityEffect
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

/-! # Record operations preserve the generator and handshake stage -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

private theorem append {ty : ContentType} {ver : Option ProtocolVersion}
    {st t : Client} {bs : Bytes} (h : appendRecord ty ver st bs = some t) :
    Same st t := by
  unfold appendRecord at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨rfl,rfl,rfl⟩
  split at h
  · split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨rfl,rfl,rfl⟩
    · cases h
  · cases h
    exact ⟨rfl,rfl,rfl⟩

private theorem write (ty : ContentType) (bs : Bytes) (ver : Option ProtocolVersion) :
    Frame (liftM (m := Op) (writeRecord ty bs ver) : AlertOp Bool) := by
  apply Frame.direct
  intro s
  let pair := match appendRecord ty ver s bs with
    | some t => (true,t)
    | none => (false,s)
  refine ⟨pair.1,pair.2,?_,?_⟩
  · change (do
      let (r,t) ← (pure pair : PartialComp (Bool × Client))
      pure (Except.ok r,t)) = _
    cases pair
    rfl
  · unfold pair
    split
    · exact append (by assumption)
    · exact ⟨rfl,rfl,rfl⟩

private theorem flight {s t : Client} {messages : List Bytes}
    (h : messages.foldlM (appendRecord ContentType.handshake none) s = some t) :
    Same s t := by
  induction messages generalizing s with
  | nil =>
    cases h
    exact ⟨rfl,rfl,rfl⟩
  | cons m ms ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,step,rest⟩ := Option.bind_eq_some_iff.mp h
    exact (append step).trans (ih rest)

private theorem send (messages : List Bytes) : Frame (writeHandshakeFlight messages) := by
  intro s
  unfold writeHandshakeFlight
  apply Done.get
  dsimp only
  split
  · rename_i t h
    exact Done.step (a := ()) (t := t) rfl (flight h)
  · exact Done.throw _

private theorem ccs : Frame writeChangeCipherSpec := by
  unfold writeChangeCipherSpec
  apply Frame.bind Frame.get
  intro st
  split
  · exact Frame.pure _
  · apply Frame.bind (write _ _ _)
    intro b
    split
    · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
    · exact Frame.throw _

private theorem update (requested : Bool) : Frame (updateReadKeys requested) := by
  unfold updateReadKeys
  apply Frame.bind Frame.get
  intro s
  split
  · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
  · exact Frame.throw _

private theorem update_out (reason : Failure) : Frame (sendKeyUpdate reason) := by
  unfold sendKeyUpdate
  apply Frame.bind Frame.get
  intro s
  split
  · split
    · apply Frame.bind (write _ _ _)
      intro b
      split
      · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
      · exact Frame.throw _
    · exact Frame.throw _
  · exact Frame.pure _

private theorem read {α : Type} (accept : Client → Fragment → Except Failure α) :
    Frame (readWith accept) := by
  unfold readWith
  apply Frame.bind Frame.get
  intro s
  dsimp only
  split
  case' h_2 => exact Frame.direct (fun _ => ⟨none,_,rfl,rfl,rfl,rfl⟩)
  apply Frame.bind (Frame.except _)
  intro _
  split
  · exact Frame.direct (fun _ => ⟨none,_,rfl,rfl,rfl,rfl⟩)
  apply Frame.bind
  · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
  intro _
  apply Frame.bind (Frame.except _)
  rintro ⟨frag,_⟩
  apply Frame.bind (Frame.except _)
  intro x
  split <;> split
  all_goals first
    | exact Frame.direct (fun _ => ⟨some x,_,rfl,rfl,rfl,rfl⟩)
    | exact fun s => Done.error (t := s)
        (e := .alert AlertDescription.unexpected_message) rfl

private theorem drop : Frame dropRecord := by
  unfold dropRecord
  apply Frame.bind Frame.get
  intro s
  split
  · exact Frame.throw _
  · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
  apply Frame.bind Frame.get
  intro st
  apply Frame.bind
  · apply Frame.loop
    intro i a
    apply Frame.bind (read _)
    rintro (_ | _)
    · exact Frame.pure _
    rename_i frag
    cases frag with
    | skipped => exact Frame.pure _
    | content ty bs =>
      dsimp only
      split
      · apply Frame.bind
        · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
        exact fun _ => Frame.pure _
      · exact Frame.pure _
  rintro ⟨(_|_),_⟩
  · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
  · exact Frame.pure _

private theorem frames_if {α : Type} {p q : AlertOp α} {c : Prop} [Decidable c]
    (hp : Frame p) (hq : Frame q) : Frame (if c then p else q) := by
  split
  · exact hp
  · exact hq

private theorem stops {α β : Type} (e : Failure) (f : α → AlertOp β) :
    Frame ((throw e : AlertOp α) >>= f) :=
  fun s => Done.error (t := s) (e := e) rfl

private theorem check_alert (legacy : Bool) (bs : Bytes) : Frame (checkAlert legacy bs) := by
  unfold checkAlert
  apply Frame.bind Frame.get
  intro s
  dsimp only
  repeat' first
    | exact Frame.pure _
    | exact Frame.throw _
    | exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
    | exact stops _ _
    | apply frames_if
    | refine Frame.bind ?_ (fun _ => ?_)
    | split

private theorem receive_alert (legacy : Bool) (bs : Bytes) :
    Frame (receiveAlertRecord legacy bs) := by
  unfold receiveAlertRecord
  apply Frame.bind (check_alert _ _)
  rintro (_ | ⟨peer,fatal⟩)
  · exact Frame.pure _
  apply Frame.bind
  · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
  intro _
  split
  · exact Frame.throw _
  · exact Frame.pure _

private theorem next (types : List HandshakeType) : Frame (nextMessage types) := by
  unfold nextMessage
  apply Frame.bind Frame.get
  intro s
  dsimp only
  repeat' first
    | exact Frame.pure _
    | exact Frame.throw _
    | exact update_out _
    | exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
    | exact stops _ _
    | apply frames_if
    | refine Frame.bind ?_ (fun _ => ?_)
    | split

end TlsAuthentication.Witness.Site.Capacity
