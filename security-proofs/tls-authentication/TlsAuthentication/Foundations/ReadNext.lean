module

public import TlsAuthentication.Foundations.ReadEffects
public import TlsAuthentication.NextMessage
import all TlsAuthentication.NextMessage
import TlsAuthentication.Witness.ClientFinish
import tls.WireTheorems
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all HostComp
import all Partial

/-! # Buffered message delivery in the initial handshake -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Bridge

variable {ans : Spec.Answers} {n j : Count} {env : Env} {s t : State}
  {x : Option Incoming} {types : List HandshakeType}

private theorem exact_bytes {bs rest : Bytes} {m : Handshake}
    (h : splitMessage types bs = .ok (some (m, rest))) :
    bs = Wire.bytes m ++ rest := by
  unfold splitMessage at h
  split at h
  · rename_i tag hi mid lo tail
    dsimp only at h
    by_cases selected : types.contains tag = true
    · rw [ite_eq_left selected] at h
      split at h
      · split at h
        · cases h
        · have dec : decode (α := Handshake) (tag :: hi :: mid :: lo :: tail) =
              some (m,rest) := Except.ok.inj h
          rw [← Witness.Site.Direct.encoded]
          exact ((LawfulCodec.decode_eq_some_iff _ _ _).mp dec).symm
      · cases h
    · rw [ite_eq_right selected] at h
      cases h
  · cases h

private theorem none_at (h : At ans n (pure none) env s x t j) :
    j = n ∧ x = none ∧ t = s := by
  have eq : n = j := congrArg Prod.snd h
  obtain ⟨msg, st⟩ := alert_pure (at_ok h)
  exact ⟨eq.symm,msg.symm,st.symm⟩

private theorem wait_at {p : Prop} [Decidable p] {action : AlertOp (Option Incoming)}
    (h : At ans n (if p then pure none else action) env s x t j) :
    (j = n ∧ x = none ∧ t = s) ∨ At ans n action env s x t j := by
  split at h
  · exact .inl (none_at h)
  · exact .inr h

public theorem next_empty_at (empty : s.received.handshakeBytes = [])
    (h : At ans n (Bridge.getNext types) env s x t j) : j = n ∧ x = none ∧ t = s := by
  unfold Bridge.getNext nextMessage at h
  obtain ⟨first, mid, i, hr, h⟩ := at_bind h
  have count : n = i := congrArg Prod.snd hr
  obtain ⟨e, e'⟩ := alert_get (at_ok hr)
  subst first mid i
  simp only [empty, List.length_nil, Nat.zero_lt_succ, decide_true, Bool.true_or, ↓reduceIte] at h
  exact none_at h

public theorem next_waiting_at {r : Receiver} (stage : s.stage = .handshake r)
    (h : At ans n (Bridge.getNext r.types) env s x t j) :
    j = n ∧ ((x = none ∧ t = s) ∨ ∃ m rest, x = some m ∧ m.msg_type ∈ r.types ∧
      (m.endsRecord = true → rest = []) ∧
      s.received.handshakeBytes = Wire.bytes m.toHandshake ++ rest ∧
      t = { s with received.handshakeBytes := rest, received.messagePosition := .outside }) := by
  unfold Bridge.getNext nextMessage at h
  obtain ⟨first, mid, i, hr, h⟩ := at_bind h
  have count : n = i := congrArg Prod.snd hr
  obtain ⟨e, e'⟩ := alert_get (at_ok hr)
  subst first mid i
  simp only [stage, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  rcases wait_at h with stop | h
  · exact ⟨stop.1, .inl stop.2⟩
  split at h
  · exact (alert_throw (at_ok h)).elim
  · exact ⟨(none_at h).1, .inl (none_at h).2⟩
  · rename_i message rest splitEq
    obtain ⟨_, mid, k, assign, endRun⟩ := at_bind h
    have a : n = k := congrArg Prod.snd assign
    have b : k = j := congrArg Prod.snd endRun
    have eq := alert_modify (at_ok assign)
    obtain ⟨rfl, rfl⟩ := alert_pure (at_ok endRun)
    exact ⟨(a.trans b).symm, .inr ⟨_, rest, rfl, split_tag splitEq,
      List.isEmpty_iff.mp, exact_bytes splitEq, eq.symm⟩⟩

end TlsAuthentication.Targets.Recorder
