module

public import TlsAuthentication.Foundations.TrackResume
public import TlsAuthentication.Foundations.ReadSize
import all TlsAuthentication.NextMessage
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Client
import all tls.ClientComp
import all tls.Wire
import all HostComp
import all Partial

/-! # Deliver complete messages from the handshake buffer

Removing an incoming message leaves both BIO queues unchanged. At the
delivery point the exact bytes, size check and end-of-record condition
are attached to the /same/ trace as the parser event and continuation.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Bridge

variable {env : Env} {ans : Spec.Answers} {n m : Count}
  {s t : State} {r : Receiver} {msg : Incoming} {rest : Bytes}

private theorem delivered (stage : s.stage = .handshake r) (ok : msg.msg_type ∈ r.types)
    (boundary : msg.endsRecord = true → rest = [])
    (decode : s.received.handshakeBytes = Wire.bytes msg.toHandshake ++ rest)
    (size : msg.msg_type = HandshakeType.certificate → msg.body.items.length ≤ 16384) :
    Effect Tracked (ReadyFor (r.resume msg)) env ans n s n
      {s with received.handshakeBytes := rest, received.messagePosition := .outside,
              events := s.events ++ [.serverMessage (parseServerMessage msg.toHandshake)]} := by
  refine ⟨[.incoming msg], [], [], rfl, by simp, rfl, rfl, (List.append_nil _).symm, ?_⟩
  intro cfg past raw out before
  simp only [List.append_nil]
  have phase := before.phase
  simp only [Phase, stage] at phase
  refine ⟨before.config, rfl, before.written.recv msg, ?_,
    join_path phase.1 (.recv msg ok .stop), .inr ⟨past, msg, rfl, boundary⟩⟩
  rw [rx_append]
  exact phase.2.take decode boundary size

private theorem next_effect {b : Bool} (pre : Possible Tracked s)
    (h : At ans n receiveMessage env s b t m) : Effect Tracked Tracked env ans n s m t := by
  unfold receiveMessage at h
  obtain ⟨_, _, _, get, h⟩ := at_bind h
  obtain ⟨rfl, rfl, rfl⟩ := at_get get
  cases stage : s.stage with
  | start | failed =>
    simp only [stage, Stage.receiver?] at h
    obtain ⟨_, rfl, rfl⟩ := at_pure h
    exact .refl
  | connected =>
    obtain ⟨_, _, _, _, before⟩ := pre
    have phase := before.phase
    simp only [Phase, stage] at phase
    simp only [stage, Stage.receiver?] at h
    obtain ⟨x, mid, j, hn, restRun⟩ := at_bind h
    obtain ⟨rfl, rfl, rfl⟩ := next_empty_at (types := postHandshake.types) phase.2.1 hn
    obtain ⟨_, rfl, rfl⟩ := at_pure (x := false) restRun
    exact .refl
  | handshake r =>
    simp only [stage, Stage.receiver?] at h
    obtain ⟨x, mid, j, hn, restRun⟩ := at_bind h
    obtain ⟨rfl, split⟩ := next_waiting_size stage hn
    rcases split with ⟨rfl, rfl⟩ | ⟨msg, rest, rfl, ok, boundary, decode, size, rfl⟩
    · obtain ⟨_, rfl, rfl⟩ := at_pure (x := false) restRun
      exact .refl
    · dsimp only at restRun
      obtain ⟨_, _, _, change, h⟩ := at_bind restRun
      obtain ⟨rfl, rfl⟩ := at_modify change
      obtain ⟨_, _, _, res, h⟩ := at_bind h
      obtain ⟨_, rfl, rfl⟩ := at_pure h
      exact (delivered stage ok boundary decode size).trans (resumed res)

/-- A drain can stop on an incomplete message or resume several times.
The terminal Finished boundary rules out accidental post-handshake input. -/
public theorem drain_effect {u : Unit} (pre : Possible Tracked s)
    (h : At ans n drainMessages env s u t m) : Effect Tracked Tracked env ans n s m t := by
  unfold drainMessages at h
  obtain ⟨_, _, _, get, h⟩ := at_bind h
  obtain ⟨rfl, rfl, rfl⟩ := at_get get
  obtain ⟨_, _, _, loop, h⟩ := at_bind h
  obtain ⟨_, rfl, rfl⟩ := at_pure h
  refine loop_effect ?_ pre loop
  intro i acc before step after j k possible body
  obtain ⟨b, mid, l, read, stop⟩ := at_bind body
  have eff := next_effect possible read
  split at stop <;> obtain ⟨_, rfl, rfl⟩ := at_pure stop <;> exact eff

end TlsAuthentication.Targets.Recorder
