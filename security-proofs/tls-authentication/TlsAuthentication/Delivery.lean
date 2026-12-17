module

public import TlsAuthentication.FlightPath
public import TlsAuthentication.NextMessage
import all TlsAuthentication.NextMessage
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.ClientComp

/-! # Message delivery and suspension in the real handshake buffer -/

namespace TlsAuthentication.Bridge
open Spec.TlsConn

variable {cfg : Config} {s t : State} {env : Env} {u : Unit}

private theorem delivered {r : Receiver} {m : Incoming} {rest : List UInt8}
    (hs : Good cfg s) (stage : s.stage = .handshake r) (allowed : m.msg_type ∈ r.types)
    (boundary : m.endsRecord = true → rest = []) (h : Ok (resume (r.resume m)) env
      {s with received.handshakeBytes := rest, received.messagePosition := .outside,
              events := s.events ++ [.serverMessage (parseServerMessage m.toHandshake)]} u t) :
    Good cfg t := by
  obtain ⟨prior, path, seen⟩ := hs.waiting r stage
  obtain ⟨_, seg⟩ := resume_segment h
  apply segment_good seg hs.config rfl
  refine ⟨prior ++ [.incoming m], join_path path (.recv m allowed .stop), ?_, ?_⟩
  · intro msg mem
    rcases List.mem_append.mp mem with old | last
    · exact List.mem_append_left _ (seen msg old)
    · cases List.mem_singleton.mp last
      exact List.mem_append_right _ List.mem_cons_self
  · exact .inr ⟨prior, m, rfl, boundary⟩

/-- A complete message follows its suspended continuation. Completion on Finished
leaves no bytes that could trigger a post-handshake key change in this drain loop. -/
public theorem receive_message_good {b : Bool} (hs : Good cfg s)
    (h : Ok receiveMessage env s b t) : Good cfg t := by
  unfold receiveMessage at h
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  cases stage : s.stage with
  | start | failed =>
    simp only [stage, Stage.receiver?] at h
    exact (alert_pure h).2 ▸ hs
  | connected =>
    simp only [stage, Stage.receiver?] at h
    obtain ⟨x, mid, hn, restRun⟩ := alert_bind h
    obtain ⟨rfl, eq⟩ := next_empty (types := postHandshake.types) (hs.connected stage).1 hn
    subst mid
    exact (alert_pure (x := false) restRun).2 ▸ hs
  | handshake r =>
    simp only [stage, Stage.receiver?] at h
    obtain ⟨x, mid, hn, restRun⟩ := alert_bind h
    rcases next_waiting stage hn with ⟨rfl, eq⟩ | ⟨msg, rest, rfl, ok, boundary, rfl⟩
    · subst mid
      exact (alert_pure (x := false) restRun).2 ▸ hs
    · dsimp only at restRun
      obtain ⟨_, _, change, h⟩ := alert_bind restRun
      obtain rfl := alert_modify change
      obtain ⟨_, _, resumed, h⟩ := alert_bind h
      obtain ⟨_, rfl⟩ := alert_pure h
      exact delivered hs stage ok boundary resumed

public theorem drain_good (hs : Good cfg s) (h : Ok drainMessages env s u t) : Good cfg t := by
  unfold drainMessages at h
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  obtain ⟨_, _, loop, h⟩ := alert_bind h
  obtain ⟨_, rfl⟩ := alert_pure h
  refine forIn_preserves (Good cfg) ?_ hs loop
  intro i acc before step after good body
  obtain ⟨b, mid, read, rest⟩ := alert_bind body
  have g := receive_message_good good read
  split at rest <;> exact (alert_pure rest).2 ▸ g

end TlsAuthentication.Bridge
