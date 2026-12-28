module

public import TlsAuthentication.Foundations.CaptureEvents
public import TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.OriginsWire
import all tls.Events
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Connection.State
import all tls.ClientComp
import all Spec

/-!
# Recorder independence of the authorization and transcript events

Two recorders can give different annotations for the same observed run.
The reported certificate event fixes the key. The order of server events
determines whether a retry occurred, and the plaintext record prefix then
fixes the final ServerHello. Neither argument needs a cryptographic assumption.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Composition Experiment

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}

private theorem Captured.key_event (h : Captured r addr x v last t b w) :
    ReportedKey v.events w.key := by
  obtain ⟨⟨_, _, _, events⟩, _, _, _, _, _, _, ev⟩ := h
  rw [← events]
  exact ev.reported

/-- The observed reference history fixes the accepted key across recorders. -/
public theorem Captured.agree_key (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') : w.key = w'.key :=
  h.reported_unique h.key_event h'.key_event

private theorem traffic_events (t : Trace) :
    Recorder.incomingEvents (Wire.traffic t) = Recorder.incomingEvents t := by
  induction t with
  | nil => rfl
  | cons step t ih =>
    cases step with
    | incoming msg => exact congrArg (List.cons (.serverMessage (parseServerMessage msg.toHandshake))) ih
    | action op ans =>
      cases op <;> exact ih

private theorem Captured.direct_iff (h : Captured r addr x v last t b w) :
    b.retry = none ↔ v.events[1]? = some (.serverMessage .encryptedExtensions) := by
  obtain ⟨⟨_, _, _, events⟩, _, ⟨_, setup, logged⟩, _, wire, run, _⟩ := h
  obtain ⟨_, rfl⟩ := Recorder.started (x := x) setup
  obtain ⟨_, _, sh, ee, _⟩ := Recorder.valid_wire wire run
  obtain ⟨_, recs⟩ := wire
  rw [← events, logged.events]
  change _ ↔ (Recorder.incomingEvents t)[1]? = _
  rw [← traffic_events t, recs]
  cases hrr : b.retry with
  | none =>
    simp [Wire.exchanges, hrr, Recorder.incomingEvents, parseServerMessage, ee,
      show HandshakeType.encrypted_extensions ≠ HandshakeType.server_hello by decide]
  | some pair =>
    simp only [Wire.exchanges, hrr, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, Recorder.incomingEvents, List.filterMap_cons,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    simp only [parseServerMessage, sh, ↓reduceIte]
    cases Codec.decodeExact (α := ServerHello) b.serverHello.body.items <;> simp

open Foundations.Origins

/-- The clear prefix is unique up to trailing input. The public event
sequence fixes which of its ServerHello messages was the final one. -/
public theorem Captured.agree_server_hello (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') :
    b.serverHello.toHandshake = b'.serverHello.toHandshake := by
  have mode := h.direct_iff.trans h'.direct_iff.symm
  obtain ⟨c, p, _, _, eq, cOk, _⟩ := bio
  obtain ⟨c', p', _, _, eq', cOk', _⟩ := bio'
  rw [List.append_assoc] at eq eq'
  let n := (c ++ (p ++ last.transport.input)).length
  obtain ⟨u, hu⟩ := scan_prefix cOk (p ++ last.transport.input) n (by
    unfold n
    rw [List.length_append]
    exact Nat.le_add_right _ _)
  have same := eq.symm.trans eq'
  obtain ⟨z, hz⟩ := scan_prefix cOk' (p' ++ last'.transport.input) n (by
    unfold n
    rw [same, List.length_append]
    exact Nat.le_add_right _ _)
  rw [same, hz] at hu
  cases left : b.retry <;> cases right : b'.retry
  · simp only [Wire.inboundClear, left, right, Option.toList_none, List.flatMap_nil,
      List.nil_append] at hu
    exact (split_message hu.symm).1
  · cases (mode.mp left).symm.trans right
  · cases (mode.mpr right).symm.trans left
  · simp only [Wire.inboundClear, left, right, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc] at hu
    exact (split_message (split_message hu.symm).2).1

public theorem Captured.agree_binding (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') : b.Binds w ↔ b'.Binds w' := by
  rw [h.binding_iff, h'.binding_iff, Wire.sentinel, Wire.sentinel,
    h.agree_server_hello h' bio bio']

namespace Game
variable {Ω S A : Type} (g : Game Ω S A)

private theorem authorization_inclusion {a : A} {ω : Ω} (hw : g.law.support ω)
    (capture : g.CaptureAll r') :
    g.AtFlight r a (fun p _ _ _ w => ¬ p.Allows p.cfg.host w.key) ω →
      g.AtFlight r' a (fun p _ _ _ w => ¬ p.Allows p.cfg.host w.key) ω := by
  rintro ⟨view, done, ok, fresh, last, t, b, w, cap, denied⟩
  obtain ⟨sent, world⟩ := (acceptance_iff (p := (g.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr ok
  obtain ⟨last', t', b', w', cap'⟩ := capture a ω view sent hw done world
  refine ⟨view, done, ok, fresh, last', t', b', w', cap', ?_⟩
  dsimp only
  rw [← cap.agree_key cap']
  exact denied

/-- Choice of a complete recorder does not affect the PKI loss. -/
public theorem authorization_independent (capture : g.CaptureAll r)
    (capture' : g.CaptureAll r') (a : A) :
    g.law.probability (g.AtFlight r a fun p _ _ _ w => ¬ p.Allows p.cfg.host w.key) =
      g.law.probability (g.AtFlight r' a fun p _ _ _ w => ¬ p.Allows p.cfg.host w.key) :=
  g.law.probability_congr fun _ hw =>
    ⟨g.authorization_inclusion hw capture', g.authorization_inclusion hw capture⟩

public theorem authorization_bound_independent (capture : g.CaptureAll r)
    (capture' : g.CaptureAll r') (e : Budget) :
    g.AuthorizationBound r e ↔ g.AuthorizationBound r' e := by
  unfold AuthorizationBound
  simp only [g.authorization_independent capture capture']

private theorem transcript_inclusion {a : A} {ω : Ω} (hw : g.law.support ω)
    (capture : g.CaptureAll r') (bio : g.RecordFaithful r) (bio' : g.RecordFaithful r') :
    g.AtFlight r a (fun _ _ _ b w => ¬ b.Binds w) ω →
      g.AtFlight r' a (fun _ _ _ b w => ¬ b.Binds w) ω := by
  rintro ⟨view, done, ok, fresh, last, t, b, w, cap, bad⟩
  obtain ⟨sent, world⟩ := (acceptance_iff (p := (g.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr ok
  obtain ⟨last', t', b', w', cap'⟩ := capture a ω view sent hw done world
  have original := bio a ω view sent last t b w hw done world cap
  have alternative := bio' a ω view sent last' t' b' w' hw done world cap'
  exact ⟨view, done, ok, fresh, last', t', b', w', cap',
    fun binds => bad ((cap.agree_binding cap' original alternative).mpr binds)⟩

/-- The recorder cannot alter the probability of a failed transcript check. -/
public theorem transcript_independent (capture : g.CaptureAll r)
    (capture' : g.CaptureAll r') (bio : g.RecordFaithful r) (bio' : g.RecordFaithful r')
    (a : A) :
    g.law.probability (g.AtFlight r a fun _ _ _ b w => ¬ b.Binds w) =
      g.law.probability (g.AtFlight r' a fun _ _ _ b w => ¬ b.Binds w) :=
  g.law.probability_congr fun _ hw =>
    ⟨g.transcript_inclusion hw capture' bio bio', g.transcript_inclusion hw capture bio' bio⟩

public theorem transcript_bound_independent (capture : g.CaptureAll r)
    (capture' : g.CaptureAll r') (bio : g.RecordFaithful r) (bio' : g.RecordFaithful r')
    (e : Budget) : g.TranscriptBound r e ↔ g.TranscriptBound r' e := by
  unfold TranscriptBound
  simp only [g.transcript_independent capture capture' bio bio']

end Game
end TlsAuthentication.Targets
