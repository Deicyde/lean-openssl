module

public import TlsAuthentication.Foundations.Tracked
public import TlsAuthentication.Foundations.ReadEffects
import all TlsAuthentication.RecordIteration
import all TlsAuthentication.FlightPath
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Client
import all tls.ClientComp
import all HostComp
import all Partial

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext

variable {env : Env} {ans : Spec.Answers} {n m : Count}
  {s t z : State} {cfg : Config} {xs : Trace} {raw out : Bytes} {u : Unit}

/-- A physical read, optionally followed by processing an alert or
buffering the decrypted handshake fragment, before delivering any message. -/
private theorem read_more {extra parts : Bytes} (waiting : ∃ r, s.stage = .handshake r)
    (frame : ReadFrame s z extra) (inbound : ReadStep s.records.readKeys z.records.readKeys extra parts)
    (config : t.cfg = z.cfg) (stage : t.stage = z.stage)
    (pos : z.received.messagePosition = .outside → t.received.messagePosition = .outside)
    (keys : t.records.readKeys = z.records.readKeys)
    (write : t.records.writeKeys = z.records.writeKeys)
    (ccs : t.records.sentChangeCipherSpec = z.records.sentChangeCipherSpec)
    (events : t.events = z.events) (rng : t.rng = z.rng)
    (input : t.transport.input = z.transport.input) (output : t.transport.output = z.transport.output)
    (buffer : t.received.handshakeBytes = z.received.handshakeBytes ++ parts) :
    Effect Tracked Tracked env ans n s n t := by
  refine ⟨[], extra, [], ?_, by simp, ?_, ?_, ?_, ?_⟩
  · rw [events, frame.events]; exact (List.append_nil _).symm
  · rw [rng, frame.rng]; rfl
  · rw [input, frame.input]
  · rw [output, frame.output, List.append_nil]
  · intro c past a b h
    obtain ⟨r, hr⟩ := waiting
    refine ⟨config.trans (frame.cfg.trans h.config), pos (by rw [frame.received,h.outside]),
      ?_, ?_⟩
    · rw [write, ccs, frame.writeKeys, frame.ccs, List.append_nil, List.append_nil]
      exact h.written
    · have pre := h.phase
      unfold Phase at pre ⊢
      rw [hr] at pre
      rw [stage, frame.stage, hr, List.append_nil]
      refine ⟨pre.1, ?_⟩
      rw [buffer, frame.received, keys]
      exact pre.2.more inbound

private theorem read_other {extra : Bytes} (waiting : ∃ r, s.stage = .handshake r)
    (frame : ReadFrame s t extra) (inbound : ReadStep s.records.readKeys t.records.readKeys extra []) :
    Effect Tracked Tracked env ans n s n t :=
  read_more waiting frame inbound rfl rfl id rfl rfl rfl rfl rfl rfl rfl (List.append_nil _).symm

private theorem read_append {extra bytes : Bytes} (waiting : ∃ r, s.stage = .handshake r)
    (frame : ReadFrame s z extra) (inbound : ReadStep s.records.readKeys z.records.readKeys extra bytes)
    (add : At ans n (liftM (appendHandshakeBytes bytes)) env z u t m) :
    Effect Tracked Tracked env ans n s m t := by
  cases add
  refine read_more waiting frame inbound rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl
  intro pos
  change (match z.received.messagePosition with
    | .headerHeld => if bytes.isEmpty then .headerHeld else .outside
    | position => position) = MessagePosition.outside
  rw [pos]

public theorem read_loop
    (drain : ∀ {s t : State} {n m : Count} {u : Unit},
      Possible Tracked s → At ans n drainMessages env s u t m → Effect Tracked Tracked env ans n s m t)
    (pre : Possible Tracked s) (h : At ans n (receiveRecords .handshake) env s u t m) :
    Effect Tracked Tracked env ans n s m t := by
  unfold receiveRecords at h
  obtain ⟨_, _, _, read, h⟩ := at_bind h
  obtain ⟨rfl, rfl, rfl⟩ := at_get read
  obtain ⟨_, _, _, loop, h⟩ := at_bind h
  obtain ⟨_, rfl, rfl⟩ := at_pure h
  refine loop_effect ?_ pre loop
  intro _ _ a _ b i j ha step
  obtain ⟨_, _, _, read, step⟩ := at_bind step
  obtain ⟨rfl, rfl, rfl⟩ := at_get read
  dsimp only at step
  split at step
  · obtain ⟨_, rfl, rfl⟩ := at_pure step
    exact .refl
  rename_i continuing
  have waiting : ∃ r, a.stage = .handshake r := by
    cases he : a.stage <;> simp [Reading.continues, he] at continuing ⊢
  obtain ⟨record, mid, count, take, step⟩ := at_bind step
  obtain rfl := read_counts take
  have input := read_input (at_ok take)
  cases record with
  | none =>
    obtain ⟨_, frame, reading, _⟩ := input (by simp)
    obtain ⟨_, rfl, rfl⟩ := at_pure step
    exact read_other waiting frame reading
  | some record =>
    cases record with
    | dropped =>
      obtain ⟨_, frame, reading, _⟩ := input (by simp)
      obtain ⟨_, rfl, rfl⟩ := at_pure step
      exact read_other waiting frame reading
    | alert bytes =>
      obtain ⟨_, frame, reading, _⟩ := input (by simp)
      obtain ⟨_, _, _, handle, step⟩ := at_bind step
      obtain ⟨_, rfl, rfl⟩ := at_pure step
      obtain rfl := alert_counts handle
      obtain ⟨fr, eq⟩ := alert_input (at_ok handle)
      exact read_more waiting frame reading fr.cfg fr.stage (by rw [fr.received]; exact id) eq
        fr.writeKeys fr.ccs fr.events fr.rng fr.input.symm fr.output
        (by rw [fr.received]; exact (List.append_nil _).symm)
    | applicationData bytes =>
      obtain ⟨_, _, _, app, _⟩ := at_bind step
      exact (Bridge.no_app_data (at_ok app)).elim
    | handshake bytes =>
      obtain ⟨_, frame, reading, _⟩ := input (by simp)
      obtain ⟨_, _, _, add, step⟩ := at_bind step
      have first := read_append waiting frame reading add
      obtain ⟨_, _, _, messages, step⟩ := at_bind step
      obtain ⟨_, rfl, rfl⟩ := at_pure step
      exact first.trans (drain (first.next ha) messages)

end TlsAuthentication.Targets.Recorder
