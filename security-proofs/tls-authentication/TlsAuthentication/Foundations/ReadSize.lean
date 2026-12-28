module

public import TlsAuthentication.Foundations.ReadNext
import all TlsAuthentication.Foundations.ReadNext
import all TlsAuthentication.NextMessage
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Wire
import all tls.Wire.Presentation
import all HostComp
import all Partial

/-! # The certificate-body cap enforced when the driver delivers a message -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Bridge

variable {ans : Spec.Answers} {n j : Count} {env : Env} {s t : State}
  {x : Option Incoming} {types : List HandshakeType}

private theorem cert_bound {bs rest : Bytes} {m : Handshake}
    (h : splitMessage types bs = .ok (some (m, rest))) (tag : m.msg_type = HandshakeType.certificate) :
    m.body.items.length ≤ 16384 := by
  have has := List.contains_iff_mem.mpr (split_tag h)
  have lookup : messageLimits.lookup m.msg_type = some 16384 := by
    rw [tag]
    decide +kernel
  have flat : m.body.items.flatMap Codec.encode = m.body.items := List.flatMap_singleton' _
  have size := m.body.le_ceiling
  rw [flat] at size
  rw [exact_bytes h] at h
  unfold splitMessage at h
  simp only [Wire.bytes, Wire.frame, List.cons_append, List.nil_append,
    has, ↓reduceIte, lookup] at h
  split at h
  · cases h
  rename_i bound
  simp only [UInt8.toNat_ofNat'] at bound
  omega

public theorem next_waiting_size {r : Receiver} (stage : s.stage = .handshake r)
    (h : At ans n (Bridge.getNext r.types) env s x t j) :
    j = n ∧ ((x = none ∧ t = s) ∨ ∃ m rest, x = some m ∧ m.msg_type ∈ r.types ∧
      (m.endsRecord = true → rest = []) ∧
      s.received.handshakeBytes = Wire.bytes m.toHandshake ++ rest ∧
      (m.msg_type = HandshakeType.certificate → m.body.items.length ≤ 16384) ∧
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
      List.isEmpty_iff.mp, exact_bytes splitEq, cert_bound splitEq, eq.symm⟩⟩

end TlsAuthentication.Targets.Recorder
