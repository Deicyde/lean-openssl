module

public import TlsAuthentication.Foundations.ShapeWritten
public import TlsAuthentication.Foundations.AnnotateEffects
public import TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Resume
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Output
import all tls.Records.Protection
import all tls.ClientComp
import all tls.Wire
import all HostComp
import all Partial

/-! # Accounting for clear writes, including fragmented retry messages -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Bridge Connect Foundations

variable {env : Env} {s t : State} {ms : List Bytes}

private theorem clear_fold (unset : s.records.writeKeys = none)
    (small : ∀ m ∈ ms, m.length < 65536)
    (fold : ms.foldlM (appendRecord ContentType.handshake none) s = some t) :
    t.records.writeKeys = none ∧ t.records.sentChangeCipherSpec = s.records.sentChangeCipherSpec ∧
    ∃ raw, t.transport.output = s.transport.output ++ raw ∧ ClearRecords raw ms.flatten := by
  induction ms generalizing s with
  | nil =>
    cases fold
    exact ⟨unset, rfl, [], (List.append_nil _).symm, .nil⟩
  | cons body tail ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨u, step, rest⟩ := Option.bind_eq_some_iff.mp fold
    unfold appendRecord at step
    dsimp only at step
    rw [unset] at step
    cases step
    obtain ⟨key, ccs, raw, eq, ok⟩ :=
      ih (s := {s with transport.output := s.transport.output ++ (plaintext ContentType.handshake s.records.version body)}) unset
        (fun m h => small m (.tail _ h)) rest
    have size := small body (.head _)
    refine ⟨key,ccs,plain ContentType.handshake s.records.version body ++ raw, ?_,
      .handshake size ok⟩
    rw [eq, ← List.append_assoc, ← Framing.handshakeRecord_eq _ _ size]
    rfl

private theorem fragment_bound (messages : List Bytes) :
    ∀ x ∈ messages.flatMap fragments, x.length < 65536 := by
  intro x hx
  obtain ⟨m, _, h⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  rw [List.length_take]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)

public theorem clear_send (h : Ok (action (.send ms)) env s () t)
    (unset : s.records.writeKeys = none)
    (small : s.records.sentChangeCipherSpec = false → ∀ m ∈ ms, m.length < 65536) :
    t.records.writeKeys = none ∧ t.records.sentChangeCipherSpec = s.records.sentChangeCipherSpec ∧
    ∃ raw, t.transport.output = s.transport.output ++ raw ∧ ClearRecords raw ms.flatten := by
  change Ok (writeHandshakeFlight ms) env s () t at h
  unfold writeHandshakeFlight at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · rename_i next fold
    have e := pure_end (x := (Except.ok (), next)) (y := (Except.ok (), t)) res
    cases e
    cases flag : s.records.sentChangeCipherSpec with
    | false =>
      simp only [unset, flag, Option.isNone_none, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at fold
      simpa only [flag] using clear_fold unset (small flag) fold
    | true =>
      simp only [unset, flag, Option.isNone_none, Bool.and_true, ↓reduceIte] at fold
      have result := clear_fold unset (fragment_bound ms) fold
      rw [Witness.Site.Direct.rejoin] at result
      simpa only [flag] using result
  · exact (alert_throw res).elim

public theorem clear_ccs (h : Ok (action .sendChangeCipherSpec) env s () t) :
    t.records.writeKeys = s.records.writeKeys ∧ t.records.sentChangeCipherSpec = true ∧
    ∃ raw, t.transport.output = s.transport.output ++ raw ∧ ClearRecords raw [] := by
  change Ok writeChangeCipherSpec env s () t at h
  unfold writeChangeCipherSpec at h
  obtain ⟨_, _, read, res⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get read
  dsimp only at res
  split at res
  · obtain ⟨_, rfl⟩ := alert_pure res
    exact ⟨rfl, by assumption, [], (List.append_nil _).symm, .nil⟩
  · let bytes := plaintext ContentType.change_cipher_spec ProtocolVersion.tls1_2 [1]
    let sent := {s with transport.output := s.transport.output ++ bytes,
                        records.sentChangeCipherSpec := true}
    have e := pure_end (x := (Except.ok (), sent)) (y := (Except.ok (), t)) res
    rw [← (Prod.mk.inj e).2]
    refine ⟨rfl, rfl, bytes, rfl, ?_⟩
    have clear : ClearRecords (plain 20 ProtocolVersion.tls1_2 [1] ++ []) [] :=
      .other (.inr rfl) (by decide) .nil
    exact clear

public theorem Written.action {xs : Trace} {out : Bytes}
    {op : ClientAction} {ans : op.Result}
    (h : Written xs out s.records.writeKeys s.records.sentChangeCipherSpec)
    (act : Ok (Bridge.action op) env s ans t) {added : Bytes}
    (add : t.transport.output = s.transport.output ++ added) :
    Written (xs ++ [.action op ans]) (out ++ added)
      t.records.writeKeys t.records.sentChangeCipherSpec := by
  unfold Written at *
  rw [visible_append]
  cases op with
  | send ms =>
    cases ans
    refine h.snoc (x := .action (.send ms) ()) ?_
    intro unset small
    obtain ⟨key, flag, raw, eq, hs⟩ := clear_send act unset small
    obtain rfl := List.append_cancel_left (add.symm.trans eq)
    exact ⟨hs, key, flag⟩
  | sendChangeCipherSpec =>
    cases ans
    refine h.snoc (x := .action .sendChangeCipherSpec ()) ?_
    obtain ⟨key, flag, raw, eq, hs⟩ := clear_ccs act
    obtain rfl := List.append_cancel_left (add.symm.trans eq)
    exact ⟨hs, key, flag⟩
  | setWriteKeys sec =>
    cases ans
    exact h.snoc (x := .action (.setWriteKeys sec) ()) trivial
  | _ =>
    obtain ⟨key, flag, eq⟩ := no_write act (by intro _ bad; cases bad) (by intro bad; cases bad)
      (by intro _ bad; cases bad)
    have nil : added = [] :=
      List.append_cancel_left ((add.symm.trans eq).trans (List.append_nil _).symm)
    rw [nil, key, flag, List.append_nil]
    first
    | simpa only [visible, List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] using h
    | rename_i a
      first
      | have ext := h.snoc (x := .action (.setReadKeys a) ans) (added := [])
          (last := s.records.writeKeys) (done := s.records.sentChangeCipherSpec)
          (by exact ⟨rfl, rfl, rfl⟩)
        rw [List.append_nil] at ext
        exact ext
      | have ext := h.snoc (x := .action (.updateReadKeys a) ans) (added := [])
          (last := s.records.writeKeys) (done := s.records.sentChangeCipherSpec)
          (by exact ⟨rfl, rfl, rfl⟩)
        rw [List.append_nil] at ext
        exact ext

end TlsAuthentication.Targets.Recorder
