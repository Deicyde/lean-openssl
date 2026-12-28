module

public import TlsAuthentication.Foundations.ReadTypes
public import TlsAuthentication.Foundations.ShapeWritten
import all tls.Connection.State
import all tls.ClientComp
import all tls.Wire

/-!
# Incoming records across arbitrary call and message boundaries

The pending record prefix can grow without delivering any message. Each
successful decode consumes one message from the old buffer plus all new
fragments. Between a delivery and its immediate actions no more records
can arrive. This matters at both changes of the read keys.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext

private theorem seq_unique {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (eq : UInt64.ofNat i = UInt64.ofNat j) : i = j := by
  have h := congrArg UInt64.toNat eq
  simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h

public theorem ReadStep.trans {k l m : Option TrafficKeys} {a x b y : Bytes}
    (head : ReadStep k l a x) (tail : ReadStep l m b y) :
    ReadStep k m (a ++ b) (x ++ y) := by
  cases head with
  | clear c =>
    cases tail with
    | clear d => exact .clear (c.append d)
  | @secure secret i j _ _ small bound add =>
    generalize h : some (TrafficKeys.mk secret (UInt64.ofNat j)) = middle at tail
    cases tail with
    | clear => contradiction
    | @secure other j' n _ _ small' bound' extend =>
      obtain ⟨rfl, eq⟩ := TrafficKeys.mk.inj (Option.some.inj h)
      obtain rfl := seq_unique bound small' eq
      refine .secure small bound' ?_
      intro more msgs rest
      rw [List.append_assoc, List.append_assoc]
      exact add _ _ (extend _ _ rest)

public inductive Rx where
  | message (m : Incoming)
  | install (sec : Secret)
  | update

@[expose] public def rxStep : Step → Option Rx
  | .incoming m => some (.message m)
  | .action (.setReadKeys sec) _ => some (.install sec)
  | .action (.updateReadKeys _) _ => some .update
  | _ => none

/-- Most recent delivery first, so a change of epoch can be inverted locally. -/
@[expose] public def rx (xs : Trace) := (xs.filterMap rxStep).reverse

@[simp] public theorem rx_append (a b : Trace) : rx (a ++ b) = rx b ++ rx a := by
  simp only [rx, List.filterMap_append, List.reverse_append]

public theorem rx_visible (xs : Trace) : rx (visible xs) = rx xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, visible_append, rx_append, rx_append, ih]
    cases x with
    | incoming => rfl
    | action op _ => cases op <;> rfl

/-- A history ending immediately after an incoming message or local action.
A read without a message is held separately until the next delivery. -/
public inductive Receipt : List Rx → Option TrafficKeys → Bytes → Bytes → Prop where
  | start : Receipt [] none [] []
  | take {past old raw k k' extra parts rest} {m : Incoming}
      (prev : Receipt past k old raw) (read : ReadStep k k' extra parts)
      (decode : old ++ parts = Wire.bytes m.toHandshake ++ rest)
      (boundary : m.endsRecord = true → rest = [])
      (size : m.msg_type = HandshakeType.certificate → m.body.items.length ≤ 16384) :
      Receipt (.message m :: past) k' rest (raw ++ extra)
  | install {past k buf raw sec} (prev : Receipt past k buf raw) :
      Receipt (.install sec :: past) (some {secret := sec}) buf raw
  | update {past k k' buf raw} (prev : Receipt past k buf raw) :
      Receipt (.update :: past) k' buf raw

variable {xs : List Rx} {k : Option TrafficKeys} {buf raw : Bytes}

/-- In a suspended receiver, include all fragments read since its last delivery. -/
@[expose] public def WaitingRead (xs : List Rx) (k : Option TrafficKeys)
    (buf raw : Bytes) : Prop :=
  ∃ key old first extra parts, Receipt xs key old first ∧
    ReadStep key k extra parts ∧ buf = old ++ parts ∧ raw = first ++ extra

public theorem Receipt.waiting (h : Receipt xs k buf raw) : WaitingRead xs k buf raw :=
  ⟨k, buf, raw, [], [], h, .refl _, (List.append_nil _).symm, (List.append_nil _).symm⟩

public theorem WaitingRead.more {key : Option TrafficKeys} {extra parts : Bytes}
    (h : WaitingRead xs k buf raw) (read : ReadStep k key extra parts) :
    WaitingRead xs key (buf ++ parts) (raw ++ extra) := by
  obtain ⟨j, old, first, more, bs, prev, step, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, _, prev, step.trans read, List.append_assoc .., List.append_assoc ..⟩

public theorem WaitingRead.take {m : Incoming} {rest : Bytes}
    (h : WaitingRead xs k buf raw) (decode : buf = Wire.bytes m.toHandshake ++ rest)
    (endOf : m.endsRecord = true → rest = [])
    (size : m.msg_type = HandshakeType.certificate → m.body.items.length ≤ 16384) :
    Receipt (.message m :: xs) k rest raw := by
  obtain ⟨_, _, _, _, _, prev, step, rfl, rfl⟩ := h
  exact .take prev step decode endOf size

private theorem at_boundary {m : Incoming} (h : Receipt (.message m :: xs) k buf raw)
    (ended : m.endsRecord = true) : buf = [] := by
  cases h with | take _ _ _ endOf _ => exact endOf ended

private theorem peel (ms : List Incoming)
    (h : Receipt (ms.map Rx.message ++ xs) k buf raw) :
    ∃ key old first extra parts, Receipt xs key old first ∧ ReadStep key k extra parts ∧
      raw = first ++ extra ∧ old ++ parts = (ms.reverse.flatMap fun m => Wire.bytes m.toHandshake) ++ buf := by
  induction ms generalizing k buf raw with
  | nil => exact ⟨_, _, _, [], [], h, .refl _, (List.append_nil _).symm, List.append_nil _⟩
  | cons m ms ih =>
    simp only [List.map_cons, List.cons_append] at h
    cases h with
    | take prev step decode _ _ =>
      obtain ⟨_, _, _, _, _, prior, read, rfl, bytes⟩ := ih prev
      refine ⟨_, _, _, _, _, prior, read.trans step, List.append_assoc .., ?_⟩
      rw [← List.append_assoc, bytes, List.append_assoc, decode]
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

private theorem closed_clear {key : Option TrafficKeys} {bs : Bytes}
    (s : ReadStep none key raw bs) : ClearRecords raw bs := by
  cases s with | clear ok => exact ok

private theorem closed_secure {sec : Secret} {key : Option TrafficKeys} {bs : Bytes}
    (s : ReadStep (some {secret := sec}) key raw bs) : ProtectedRecords sec 0 raw bs := by
  generalize h : some (TrafficKeys.mk sec 0) = middle at s
  cases s with
  | clear => contradiction
  | @secure other i j _ _ small _ step =>
    obtain ⟨rfl, eq⟩ := TrafficKeys.mk.inj (Option.some.inj h)
    have zero : i = 0 := seq_unique small (by decide) eq.symm
    subst i
    simpa only [List.append_nil] using step [] [] .nil

private def clearMessages (b : Wire) : List Incoming :=
  b.serverHello :: b.retry.toList.map Prod.fst

private def protectedMessages (b : Wire) : List Incoming :=
  b.finished :: b.signature :: b.certificate :: b.request.toList ++ [b.extensions]

private theorem clear_data (b : Wire) :
    ((clearMessages b).reverse.flatMap fun m => Wire.bytes m.toHandshake) = b.inboundClear := by
  cases eq : b.retry <;> simp [clearMessages, Wire.inboundClear, eq]

private theorem protected_data (b : Wire) :
    ((protectedMessages b).reverse.flatMap fun m => Wire.bytes m.toHandshake) =
    b.encryptedFlight := by
  cases eq : b.request <;>
    simp [protectedMessages, Wire.encryptedFlight, eq, List.append_assoc]

private theorem expected {b : Wire} {w : Flight} {xs : Trace} {final : List Bytes}
    (shape : visible xs = preludeSteps b ++ [.action (.setReadKeys w.before.serverHandshakeSecret) ()] ++
      protectedSteps b ++ [.action .sendChangeCipherSpec (), .action (.setWriteKeys w.completed.clientHandshakeSecret) (),
        .action (.send final) (), .action (.setReadKeys w.completed.serverApplicationSecret) (),
        .action (.setWriteKeys w.completed.clientApplicationSecret) ()]) :
    rx xs = .install w.completed.serverApplicationSecret ::
      ((protectedMessages b).map Rx.message ++ .install w.before.serverHandshakeSecret ::
        ((clearMessages b).map Rx.message ++ [])) := by
  rw [← rx_visible, shape]
  cases eq : b.retry <;> cases req : b.request <;>
    simp [preludeSteps, protectedSteps, rx, clearMessages, protectedMessages, eq, req] <;> rfl

public theorem Receipt.finish {b : Wire} {w : Flight} {xs : Trace} {final : List Bytes}
    (recorded : Receipt (rx xs) k buf raw)
    (shape : visible xs = preludeSteps b ++ [.action (.setReadKeys w.before.serverHandshakeSecret) ()] ++
      protectedSteps b ++ [.action .sendChangeCipherSpec (), .action (.setWriteKeys w.completed.clientHandshakeSecret) (),
        .action (.send final) (), .action (.setReadKeys w.completed.serverApplicationSecret) (),
        .action (.setWriteKeys w.completed.clientApplicationSecret) ()])
    (hello : b.serverHello.endsRecord = true) (finished : b.finished.endsRecord = true) :
    ∃ clear encrypted, raw = clear ++ encrypted ∧ ClearRecords clear b.inboundClear ∧
      ProtectedRecords w.before.serverHandshakeSecret 0 encrypted b.encryptedFlight := by
  rw [expected shape] at recorded
  cases recorded with
  | install flight =>
    have endOf := at_boundary (m := b.finished) flight finished
    obtain ⟨_, old, first, enc, bs, restart, step, rfl, msgs⟩ :=
      peel (protectedMessages b) flight
    cases restart with
    | install prior =>
      have cut := at_boundary (m := b.serverHello) prior hello
      obtain ⟨_, _, _, raw, plain, init, openStep, rfl, clear⟩ := peel (clearMessages b) prior
      cases init
      rw [cut, clear_data, List.append_nil, List.nil_append] at clear
      rw [cut, endOf, protected_data, List.append_nil, List.nil_append] at msgs
      rw [List.nil_append]
      exact ⟨_, _, rfl, clear ▸ closed_clear openStep, msgs ▸ closed_secure step⟩

end TlsAuthentication.Targets.Recorder
