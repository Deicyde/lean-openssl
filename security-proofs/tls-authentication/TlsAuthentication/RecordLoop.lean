module

public import TlsAuthentication.Bridge
import Init.Data.Range.Lemmas

/-! # Successful iterations of a record or handshake loop -/

namespace TlsAuthentication.Bridge
open Spec.TlsConn

/-- The fields used to identify the suspended handshake, its configuration and events.
Opening a record can change the read keys or the transport buffers. -/
public structure Frame (s t : State) : Prop where
  cfg : t.cfg = s.cfg
  stage : t.stage = s.stage
  events : t.events = s.events
  position : t.received.messagePosition = s.received.messagePosition

public theorem Frame.refl (s : State) : Frame s s := ⟨rfl, rfl, rfl, rfl⟩

public theorem Frame.trans {s m t : State} (a : Frame s m) (b : Frame m t) : Frame s t :=
  ⟨b.cfg.trans a.cfg, b.stage.trans a.stage, b.events.trans a.events,
    b.position.trans a.position⟩

/-- Both a loop break and an ordinary iteration must preserve the invariant. This
lemma applies also to the hidden accumulator for an early return inside a loop. -/
public theorem forIn_preserves {β : Type} {range : Std.Legacy.Range} {init y : β}
    {f : Nat → β → AlertOp (ForInStep β)} {env : Env} {s t : State}
    (I : State → Prop) (body : ∀ i acc s x t, I s → Ok (f i acc) env s x t → I t)
    (hs : I s) (h : Ok (forIn range init f) env s y t) : I t := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  generalize List.range' _ _ _ = is at h
  induction is generalizing init s with
  | nil =>
    rw [List.forIn_nil] at h
    exact (alert_pure h).2 ▸ hs
  | cons i is ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, mid, run, rest⟩ := alert_bind h
    have kept := body i init s step mid hs run
    cases step with
    | done b => exact (alert_pure (x := b) rest).2 ▸ kept
    | yield b => exact ih kept rest

end TlsAuthentication.Bridge
