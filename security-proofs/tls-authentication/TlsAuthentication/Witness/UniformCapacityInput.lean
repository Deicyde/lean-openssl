module

public import TlsAuthentication.Witness.UniformCapacityProgram
import all TlsAuthentication.Witness.UniformCapacityProgram
import all TlsAuthentication.Witness.UniformCapacityEffect
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.UniformCapacityFrames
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

/-! # Preservation across message, record and handshake loops -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

private theorem message : Holds Ready receiveMessage := by
  intro s hs
  unfold receiveMessage
  apply Done.get
  split
  case' h_2 => exact Done.pure hs
  rename_i r receiver
  apply Done.bind (next r.types s)
  rintro (_ | m) t same
  · exact Done.pure (same.ready hs)
  have safe : Safe (r.resume m) t.rng := by
    rw [same.1]
    unfold Ready at hs
    cases stage : s.stage <;> rw [stage] at hs receiver <;>
      simp only [Stage.receiver?,Option.some.injEq,reduceCtorEq] at receiver
    · subst r; exact hs m
    · subst r; exact post _ _
  let u := {t with events := t.events ++ [Event.serverMessage (parseServerMessage m)]}
  refine Done.next (a := ()) (t := u) rfl ?_
  apply Done.bind (restart (s := u) safe)
  exact fun _ _ ok => Done.pure ok

private theorem drain : Holds Ready drainMessages := by
  unfold drainMessages
  apply Holds.bind Frame.get.ready
  intro _
  refine Holds.bind (Holds.loop ?_) (fun _ => Holds.pure _ )
  intro i a
  apply Holds.bind message
  intro b
  split <;> exact Holds.pure _

private theorem accept (reading : Bool) (bs : Bytes) : Frame (acceptApplicationData reading bs) := by
  unfold acceptApplicationData
  apply Frame.bind Frame.get
  intro _
  apply frames_if
  · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
  · exact stops _ _

private theorem buffer (bs : Bytes) : Frame (appendHandshakeBytes bs) := by
  exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)

private theorem records (goal : Reading) : Holds Ready (receiveRecords goal) := by
  unfold receiveRecords
  apply Holds.bind Frame.get.ready
  intro _
  refine Holds.bind (Holds.loop ?_) (fun _ => Holds.pure _ )
  intro i a
  apply Holds.bind Frame.get.ready
  intro s
  split
  · exact Holds.pure _
  apply Holds.bind
  · unfold readRecord; exact (read _).ready
  rintro (_ | frag)
  · exact Holds.pure _
  cases frag with
  | dropped => exact Holds.pure _
  | alert bs =>
    apply Holds.bind (receive_alert _ bs).ready
    exact fun _ => Holds.pure _
  | applicationData bs =>
    apply Holds.bind (accept _ bs).ready
    intro _
    split <;> exact Holds.pure _
  | handshake bs =>
    apply Holds.bind (buffer bs).ready
    intro _
    split
    · exact Holds.pure _
    · apply Holds.bind drain
      exact fun _ => Holds.pure _

private theorem initial : Holds Ready receiveHandshake := by
  have tail : Holds Ready (do
      unless (← get).stage matches .handshake _ do return
      if (← get).receivedClose then dropRecord
      else
        receiveRecords .handshake
        let st ← get
        if (st.stage matches .handshake _) && st.receivedClose then
          modify ({ · with status.wantRead := true })) := by
    apply Holds.bind Frame.get.ready
    intro s
    split
    · apply Holds.bind Frame.get.ready
      intro t
      split
      · exact drop.ready
      apply Holds.bind (records _)
      intro _
      apply Holds.bind Frame.get.ready
      intro u
      apply Frame.ready
      apply frames_if
      · exact Frame.direct (fun _ => ⟨(),_,rfl,rfl,rfl,rfl⟩)
      · exact Frame.pure _
    · exact Holds.pure _
  intro s hs
  unfold receiveHandshake
  apply Done.get
  split
  · rename_i stage
    apply Done.get
    have safe : Safe (handshake s.cfg) s.rng := by
      unfold Ready at hs
      rw [stage] at hs
      exact hs
    apply Done.bind (restart safe)
    exact fun _ _ ok => tail _ ok
  · exact tail _ hs

private theorem inspect {α β : Type} {p : AlertOp α} {f : Except Failure α → AlertOp β}
    {s : Client} {Q : β → Client → Prop} (h : Done p s (fun _ t => Ready t))
    (go : ∀ z t, (∀ a, z = .ok a → Ready t) → Done (f z) t Q) :
    Done ((liftM (m := Op) p.run : AlertOp _) >>= f) s Q := by
  apply Done.bind (P := fun z t => ∀ a, z = .ok a → Ready t) _ go
  change Silent (p.run >>= fun z => pure (Except.ok z)) s _
  apply Silent.bind h
  intro z t hz
  apply Silent.pure
  intro a ha
  cases ha
  exact hz

private theorem continue_ : Holds Ready continueHandshake := by
  intro s hs
  unfold continueHandshake
  apply Done.get
  split
  case' isFalse => exact initial s hs
  apply Done.get
  split
  · exact drop.ready s hs
  apply inspect (records .restOfMessage s hs)
  intro result t kept
  apply Done.get
  cases result with
  | error e =>
    cases t.receivedClose
    · exact Done.error (e := e) (t := t) rfl
    · exact Done.error (e := e) (t := {t with status.wantRead := true}) rfl
  | ok a =>
    have good := kept a rfl
    cases t.receivedClose
    · refine Done.next (a := a) (t := t) rfl ?_
      exact Done.bind (p := receiveMessage) (f := fun _ => pure ()) (message t good)
        (fun _ _ h => Done.pure h)
    · exact Done.step (a := ()) (t := {t with status.wantRead := true}) rfl good

end TlsAuthentication.Witness.Site.Capacity
