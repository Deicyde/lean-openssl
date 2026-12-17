module

public import TlsAuthentication.Bridge
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Wire
import all tls.Wire.Presentation

/-! # Message delivery during the initial handshake -/

namespace TlsAuthentication.Bridge
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

/-- Expose the driver's actual buffer operation for reasoning about receive paths. -/
public def getNext (types : List HandshakeType) : AlertOp (Option Incoming) := nextMessage types

/-- The header byte used by the dispatch filter is the tag of the decoded message. -/
private theorem decoded_tag {tag : UInt8} {bs rest : List UInt8} {m : Handshake}
    (h : decode (α := Handshake) (tag :: bs) = some (m, rest)) : m.msg_type = tag := by
  change ((decode (α := opaque<0..2^24-1>) bs).bind (fun (v, tail) =>
    some ((tag, v), tail))).map (fun ((t, v), tail) => ((⟨t, v⟩ : Handshake), tail))
    = some (m, rest) at h
  cases e : decode (α := opaque<0..2^24-1>) bs with
  | none => rw [e] at h; cases h
  | some pair =>
    obtain ⟨v, tail⟩ := pair
    rw [e] at h
    cases h
    rfl

private theorem split_tag {types : List HandshakeType} {bs rest : List UInt8} {m : Handshake}
    (h : splitMessage types bs = .ok (some (m, rest))) : m.msg_type ∈ types := by
  unfold splitMessage at h
  split at h
  · rename_i tag hi mid lo tail
    dsimp only at h
    by_cases selected : types.contains tag = true
    · rw [ite_eq_left selected] at h
      split at h
      · split at h
        · cases h
        · have tagEq := decoded_tag (tag := tag) (bs := hi :: mid :: lo :: tail)
            (m := m) (rest := rest) (Except.ok.inj h)
          rw [tagEq]
          exact List.contains_iff_mem.mp selected
      · cases h
    · rw [ite_eq_right selected] at h
      cases h
  · cases h

public theorem next_empty {env : Env} {s t : State} {x : Option Incoming}
    {types : List HandshakeType} (empty : s.received.handshakeBytes = [])
    (h : Ok (getNext types) env s x t) : x = none ∧ t = s := by
  unfold getNext nextMessage at h
  obtain ⟨first, mid, hr, h⟩ := alert_bind h
  obtain ⟨e, e'⟩ := alert_get hr
  subst first mid
  simp only [empty, List.length_nil, Nat.zero_lt_succ, decide_true, Bool.true_or, ↓reduceIte] at h
  exact ⟨(alert_pure h).1.symm, (alert_pure h).2.symm⟩

private theorem wait_or_continue {env : Env} {s t : State} {x : Option Incoming}
    {p : Prop} [Decidable p] {action : AlertOp (Option Incoming)}
    (h : Ok (if p then pure none else action) env s x t) :
    (x = none ∧ t = s) ∨ Ok action env s x t := by
  split at h
  · exact .inl ⟨(alert_pure h).1.symm, (alert_pure h).2.symm⟩
  · exact .inr h

public theorem next_waiting {env : Env} {s t : State} {x : Option Incoming} {r : Receiver}
    (stage : s.stage = .handshake r) (h : Ok (getNext r.types) env s x t) :
    (x = none ∧ t = s) ∨ ∃ m rest, x = some m ∧ m.msg_type ∈ r.types ∧
      (m.endsRecord = true → rest = []) ∧
      t = { s with received.handshakeBytes := rest, received.messagePosition := .outside } := by
  unfold getNext nextMessage at h
  obtain ⟨first, mid, hr, h⟩ := alert_bind h
  obtain ⟨e, e'⟩ := alert_get hr
  subst first mid
  simp only [stage, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  rcases wait_or_continue h with stopped | h
  · exact .inl stopped
  split at h
  · exact (alert_throw h).elim
  · exact .inl ⟨(alert_pure h).1.symm, (alert_pure h).2.symm⟩
  · rename_i message rest splitEq
    obtain ⟨_, mid, assign, endRun⟩ := alert_bind h
    have eq := alert_modify assign
    obtain ⟨rfl, rfl⟩ := alert_pure endRun
    exact .inr ⟨_, rest, rfl, split_tag splitEq, List.isEmpty_iff.mp, eq.symm⟩

end TlsAuthentication.Bridge
