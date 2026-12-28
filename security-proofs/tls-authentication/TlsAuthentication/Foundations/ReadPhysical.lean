module

public import TlsAuthentication.Foundations.ReadTypes
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Connection.State
import all tls.Records.Protection
import all tls.Records.Input
import all Partial
import all HostComp

/-! # Separating the raw bytes taken by readWith from the caller's acceptance test -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.Tlsrecord Bridge Connect

variable {α : Type} {env : Env} {s t : State} {u : Unit}

private theorem except_ok {a : Except Failure α} {x : α}
    (h : Ok (liftM a : AlertOp α) env s x t) : a = .ok x ∧ s = t := by
  cases a with
  | ok v =>
    obtain ⟨rfl, rfl⟩ := alert_pure (x := v) h
    exact ⟨rfl,rfl⟩
  | error e => exact (alert_throw (e := e) h).elim

private def RawRead (accept : State → Fragment → Except Failure α) (s : State)
    (r : Option α) (t : State) : Prop :=
  ∃ raw, ReadFrame s t raw ∧ t.receivedClose = s.receivedClose ∧
    ((r = none ∧ raw = [] ∧ t.records.readKeys = s.records.readKeys) ∨
      ∃ h : Header, ∃ bytes fragment item,
        r = some item ∧ raw = Codec.encode h ++ bytes ∧ bytes.length = h.length.toNat ∧
        checkHeader s.records h = .ok () ∧
        openFragment s.records h bytes = .ok (fragment, t.records.readKeys) ∧
        accept s fragment = .ok item)

private theorem partial_input {accept : State → Fragment → Except Failure α} {r : Option α}
    (h : Ok (liftM (m := Op) (do
      modify ({ · with status.wantRead := true, transport.inputExhausted := true })
      return none)) env s r t) : RawRead accept s r t := by
  have e := pure_end (α := Except Failure (Option α) × State) (x := (Except.ok none,
    { s with status.wantRead := true, transport.inputExhausted := true }))
    (y := (Except.ok r, t)) h
  cases e
  exact ⟨[], ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, .inl ⟨rfl,rfl,rfl⟩⟩

private theorem raw_read {accept : State → Fragment → Except Failure α} {r : Option α}
    (h : Ok (readWith accept) env s r t) : RawRead accept s r t := by
  unfold readWith at h
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  dsimp only at h
  split at h
  case' h_2 => exact partial_input h
  rename_i hd body decoded
  obtain ⟨_, _, check, h⟩ := alert_bind h
  obtain ⟨checked, rfl⟩ := except_ok check
  split at h
  · exact partial_input h
  rename_i enough
  have width : (body.take hd.length.toNat).length = hd.length.toNat := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt enough)]
  letI : LawfulCodec Header :=
    LawfulCodec.ofFields (β := Header) (fun h => (h.type, h.legacy_record_version, h.length))
      (fun h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ => rfl) (fun _ => rfl)
  have input : s.transport.input =
      (Codec.encode hd ++ body.take hd.length.toNat) ++ body.drop hd.length.toNat := by
    rw [List.append_assoc, List.take_append_drop]
    exact ((LawfulCodec.decode_eq_some_iff _ _ _).mp decoded).symm
  obtain ⟨_, _, changeState, h⟩ := alert_bind h
  obtain rfl := alert_modify changeState
  obtain ⟨⟨frag, keys⟩, _, opened, h⟩ := alert_bind h
  obtain ⟨didOpen, rfl⟩ := except_ok opened
  obtain ⟨item, _, accepted, h⟩ := alert_bind h
  obtain ⟨didAccept,rfl⟩ := except_ok accepted
  cases frag <;> dsimp only at h <;> split at h
  all_goals
    obtain ⟨_, _, modified, h⟩ := alert_bind h
    first
    | exact (alert_throw modified).elim
    | obtain rfl := alert_modify modified
      obtain ⟨rfl, rfl⟩ := alert_pure h
      exact ⟨_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,input,rfl⟩, rfl,
        .inr ⟨hd,_,_,item,rfl,rfl,width,checked,didOpen,didAccept⟩⟩

/-- Once the reader is closed its discard operation may consume complete
records, but it cannot reopen the reader or deliver another message. -/
public theorem drop_input (h : Ok dropRecord env s u t) (closed : s.receivedClose = true) :
    ∃ raw, ReadFrame s t raw ∧ t.receivedClose = true := by
  unfold dropRecord at h
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  dsimp only at h
  split at h
  · obtain ⟨_, _, bad, _⟩ := alert_bind h
    exact (alert_throw bad).elim
  · obtain rfl := alert_modify h
    exact ⟨[], ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl⟩
  obtain ⟨_, _, get, h⟩ := alert_bind h
  obtain ⟨rfl, rfl⟩ := alert_get get
  obtain ⟨result, mid, loop, h⟩ := alert_bind h
  have kept : ∃ raw, ReadFrame s mid raw ∧ mid.receivedClose = true := by
    refine forIn_preserves (fun x => ∃ raw, ReadFrame s x raw ∧ x.receivedClose = true)
      ?_ ⟨[],ReadFrame.refl s,closed⟩ loop
    rintro _ _ a _ b ⟨raw,fr,shut⟩ step
    obtain ⟨frag, next, read, step⟩ := alert_bind step
    obtain ⟨more, tail, eq,_⟩ := raw_read read
    have before := fr.trans tail
    have still := eq.trans shut
    cases frag with
    | none =>
      obtain ⟨_,rfl⟩ := alert_pure step
      exact ⟨_,before,still⟩
    | some frag =>
      cases frag with
      | skipped =>
        obtain ⟨_,rfl⟩ := alert_pure step
        exact ⟨_,before,still⟩
      | content type bytes =>
        dsimp only at step
        split at step
        · obtain ⟨_, _, modified, step⟩ := alert_bind step
          obtain rfl := alert_modify modified
          obtain ⟨_, rfl⟩ := alert_pure step
          exact ⟨_,before.trans (raw := raw ++ more) (more := [])
            ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,still⟩
        · obtain ⟨_,rfl⟩ := alert_pure step
          exact ⟨_,before,still⟩
  split at h
  · exact (alert_pure h).2 ▸ kept
  · obtain rfl := alert_modify h
    obtain ⟨raw,fr,_⟩ := kept
    exact ⟨_,fr.trans (more := []) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl⟩

end TlsAuthentication.Targets.Recorder
