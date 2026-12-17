module

public import TlsAuthentication.CertificateEvent
public import TlsAuthentication.Driver
public import TlsAuthentication.RecordLoop

/-! # The initial handshake across calls

While suspended we keep a proof of how the actual receive continuation was reached.
Before entering the post-handshake protocol, a connected state must retain evidence
for the secrets installed in both directions and have no trailing handshake bytes.
-/

namespace TlsAuthentication.Bridge
open Spec.TlsConn Experiment

@[expose] public def Seen (xs : Trace) (es : List Event) : Prop :=
  ∀ m, Step.incoming m ∈ xs → Event.serverMessage (parseServerMessage m.toHandshake) ∈ es

@[expose] public def Waiting (cfg : Config) (es : List Event) (r : Receiver) : Prop :=
  ∃ xs, Follows (handshake cfg) xs (.awaitMessage r.types r.resume) ∧ Seen xs es

public structure Good (cfg : Config) (s : State) : Prop where
  config : s.cfg = cfg
  outside : s.received.messagePosition = .outside
  waiting : ∀ r, s.stage = .handshake r → Waiting cfg s.events r
  connected : s.stage = .connected →
    s.received.handshakeBytes = [] ∧ ∃ w, Evidence cfg s w

/-- Fatal calls may discard the invariant because the failed stage is absorbing for
the allowed connect, error and memory BIO operations. -/
@[expose] public def Safe (cfg : Config) (s : State) : Prop := s.stage = .failed ∨ Good cfg s

variable {cfg : Config} {s t : State}

public theorem Good.frame (h : Good cfg s) (same : Frame s t)
    (records : t.records = s.records) (bytes : t.received.handshakeBytes = s.received.handshakeBytes) :
    Good cfg t := by
  refine ⟨same.cfg.trans h.config, same.position.trans h.outside, ?_, ?_⟩
  · intro r hr
    rw [same.events]
    exact h.waiting r (same.stage.symm.trans hr)
  · intro done
    obtain ⟨empty, w, e⟩ := h.connected (same.stage.symm.trans done)
    refine ⟨bytes.trans empty, w, e.flight, ?_, ?_, ?_⟩
    · rw [same.events]; exact e.reported
    · rw [records]; exact e.read
    · rw [records]; exact e.write

public theorem Safe.frame (h : Safe cfg s) (same : Frame s t)
    (records : t.records = s.records) (bytes : t.received.handshakeBytes = s.received.handshakeBytes) :
    Safe cfg t :=
  h.elim (fun failed => .inl (same.stage.trans failed))
    (fun live => .inr (live.frame same records bytes))

public theorem Good.frame_waiting (h : Good cfg s) (same : Frame s t)
    (waiting : ∃ r, s.stage = .handshake r) : Good cfg t := by
  refine ⟨same.cfg.trans h.config, same.position.trans h.outside, ?_, ?_⟩
  · intro r hr
    rw [same.events]
    exact h.waiting r (same.stage.symm.trans hr)
  · obtain ⟨r, hr⟩ := waiting
    rw [same.stage, hr]
    intro e
    cases e

end TlsAuthentication.Bridge
