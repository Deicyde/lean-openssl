module

public import TlsAuthentication.Foundations.AnnotateActions
import all TlsAuthentication.Resume
import all TlsAuthentication.Targets.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Random
import all tls.Wire
import all TlsAuthentication.Connect
import all TlsAuthentication.Bridge
import all tls.Connection.State
import all tls.Connection.Driver
import all Partial
import all HostComp

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn Spec.Tlsext

open Bridge Connect
variable {env : Env} {s t : State} {u : Unit}

public theorem draw_preserved {src : RandomSource} {k : Nat} {bs : Bytes}
    (h : Ok (action (.draw src k)) env s bs t) :
    t.transport = s.transport ∧ t.records = s.records := by
  unfold action runAction at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  obtain ⟨seen, mid, getEnv, res⟩ := alert_bind res
  have eq := pure_end (x := (Except.ok env, s)) (y := (Except.ok seen, mid)) getEnv
  cases eq
  obtain ⟨reply, _, drawn, res⟩ := alert_bind res
  obtain rfl := Bridge.lifted_frame drawn
  split at res
  · obtain ⟨_, _, update, ret⟩ := alert_bind res
    obtain rfl := alert_modify update
    obtain ⟨_, rfl⟩ := alert_pure ret
    exact ⟨rfl, rfl⟩
  · exact (alert_throw res).elim

private theorem update_preserved {requested : Bool}
    (h : Ok (action (.updateReadKeys requested)) env s u t) :
    t.transport = s.transport ∧ t.records.writeKeys = s.records.writeKeys ∧
    t.records.sentChangeCipherSpec = s.records.sentChangeCipherSpec := by
  unfold action runAction updateReadKeys at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl,rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · rename_i keys _
    obtain ⟨_, _, readKeys, rest⟩ := alert_bind res
    obtain rfl := Bridge.read_action (sec := keys.next.secret) readKeys
    obtain rfl := alert_modify rest
    exact ⟨rfl, rfl, rfl⟩
  · exact (alert_throw res).elim

public theorem no_write {op : ClientAction} {x : op.Result} (h : Ok (action op) env s x t)
    (notSend : ∀ ms, op ≠ .send ms) (notCCS : op ≠ .sendChangeCipherSpec)
    (notSet : ∀ sec, op ≠ .setWriteKeys sec) :
    t.records.writeKeys = s.records.writeKeys ∧
    t.records.sentChangeCipherSpec = s.records.sentChangeCipherSpec ∧
    t.transport.output = s.transport.output := by
  cases op with
  | send => exact (notSend _ rfl).elim
  | sendChangeCipherSpec => exact (notCCS rfl).elim
  | setWriteKeys => exact (notSet _ rfl).elim
  | setReadKeys => obtain rfl := Bridge.read_action h; exact ⟨rfl,rfl,rfl⟩
  | updateReadKeys =>
    obtain ⟨same,w,c⟩ := update_preserved h
    exact ⟨w,c,congrArg Transport.output same⟩
  | now =>
    have eq := pure_end (x := (Except.ok env.now,s)) (y := (Except.ok x,t)) h
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  | draw =>
    obtain ⟨a,b⟩ := draw_preserved h
    rw [a,b]
    exact ⟨rfl,rfl,rfl⟩

private def Out (s t : State) : Prop :=
  t.transport.input = s.transport.input ∧
  (∃ more, t.transport.output = s.transport.output ++ more) ∧
  t.records.readKeys = s.records.readKeys

private theorem Out.trans {mid : State} (h : Out s mid) (k : Out mid t) : Out s t := by
  obtain ⟨a,⟨first,b⟩,c⟩ := h
  obtain ⟨d,⟨last,e⟩,f⟩ := k
  exact ⟨d.trans a,⟨first ++ last,by rw [e,b,List.append_assoc]⟩,f.trans c⟩

private theorem append_out {msg : Bytes}
    (h : appendRecord ContentType.handshake none s msg = some t) : Out s t := by
  unfold appendRecord at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨rfl, ⟨_,rfl⟩, rfl⟩
    · cases h
  · cases h
    exact ⟨rfl, ⟨_,rfl⟩, rfl⟩

private theorem flight_out {messages : List Bytes}
    (h : messages.foldlM (appendRecord ContentType.handshake none) s = some t) : Out s t := by
  induction messages generalizing s with
  | nil =>
    cases h
    exact ⟨rfl, ⟨[],(List.append_nil _).symm⟩, rfl⟩
  | cons m ms ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_, step, rest⟩ := Option.bind_eq_some_iff.mp h
    exact (append_out step).trans (ih rest)

private theorem send_out {messages : List Bytes}
    (h : Ok (writeHandshakeFlight messages) env s u t) : Out s t := by
  unfold writeHandshakeFlight at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl,rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · rename_i next eq
    have e := pure_end (x := (Except.ok (), next)) (y := (Except.ok u, t)) res
    cases e
    exact flight_out eq
  · exact (alert_throw res).elim

private theorem change_out (h : Ok writeChangeCipherSpec env s u t) : Out s t := by
  unfold writeChangeCipherSpec at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · obtain ⟨_, rfl⟩ := alert_pure res
    exact ⟨rfl,⟨[],(List.append_nil _).symm⟩,rfl⟩
  · let bytes := plaintext ContentType.change_cipher_spec ProtocolVersion.tls1_2 [1]
    let sent := {s with transport.output := s.transport.output ++ bytes,
                        records.sentChangeCipherSpec := true}
    have e := pure_end (x := (Except.ok (), sent)) (y := (Except.ok u, t)) res
    rw [← (Prod.mk.inj e).2]
    exact ⟨rfl,⟨bytes,rfl⟩,rfl⟩

/-- Successful actions consume no BIO input. They extend the output in
order and leave the read epoch intact except at explicit key changes. -/
public theorem action_effect {op : ClientAction} {ans : op.Result}
    (h : Ok (action op) env s ans t) :
    t.transport.input = s.transport.input ∧
    (∃ more, t.transport.output = s.transport.output ++ more) ∧
    t.received.handshakeBytes = s.received.handshakeBytes ∧
    (match op with
    | .setReadKeys k => t.records.readKeys = some {secret := k}
    | .updateReadKeys .. => True
    | _ => t.records.readKeys = s.records.readKeys) := by
  have held := congrArg Received.handshakeBytes (Bridge.action_frame h).2.2
  cases op with
  | send messages =>
    obtain ⟨a,b,c⟩ := send_out h
    exact ⟨a,b,held,c⟩
  | sendChangeCipherSpec =>
    obtain ⟨a,b,c⟩ := change_out h
    exact ⟨a,b,held,c⟩
  | setReadKeys =>
    obtain rfl := Bridge.read_action h
    exact ⟨rfl,⟨[],(List.append_nil _).symm⟩,held,rfl⟩
  | setWriteKeys =>
    obtain rfl := Bridge.write_action h
    exact ⟨rfl,⟨[],(List.append_nil _).symm⟩,held,rfl⟩
  | updateReadKeys =>
    rw [(update_preserved h).1]
    exact ⟨rfl,⟨[],(List.append_nil _).symm⟩,held,trivial⟩
  | draw =>
    obtain ⟨a,b⟩ := draw_preserved h
    rw [a,b]
    exact ⟨rfl,⟨[],(List.append_nil _).symm⟩,held,rfl⟩
  | now =>
    have eq := pure_end (x := (Except.ok env.now,s)) (y := (Except.ok ans,t)) h
    cases eq
    exact ⟨rfl,⟨[],(List.append_nil _).symm⟩,held,rfl⟩

end TlsAuthentication.Targets.Recorder
