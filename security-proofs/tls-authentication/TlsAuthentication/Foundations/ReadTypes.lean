module

public import TlsAuthentication.Targets.Records
public import TlsAuthentication.RecordFrame
public import tls.Records.Input
import all tls.Connection.State
import all tls.Wire

/-! # Accounting for raw record prefixes and decrypted handshake bytes -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext

/-- Only handshake fragments contribute bytes to message reassembly. -/
@[expose] public def readBytes : Option RecordContent → Bytes
  | some (.handshake bytes) => bytes
  | _ => []

/-- A read cannot change these fields, even when it needs more input. -/
public structure ReadFrame (s t : State) (raw : Bytes) : Prop where
  cfg : t.cfg = s.cfg
  rng : t.rng = s.rng
  stage : t.stage = s.stage
  events : t.events = s.events
  received : t.received = s.received
  writeKeys : t.records.writeKeys = s.records.writeKeys
  ccs : t.records.sentChangeCipherSpec = s.records.sentChangeCipherSpec
  input : s.transport.input = raw ++ t.transport.input
  output : t.transport.output = s.transport.output

public theorem ReadFrame.refl (s : State) : ReadFrame s s [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem ReadFrame.trans {s t u : State} {raw more : Bytes}
    (first : ReadFrame s t raw) (second : ReadFrame t u more) : ReadFrame s u (raw ++ more) :=
  ⟨second.cfg.trans first.cfg, second.rng.trans first.rng, second.stage.trans first.stage,
   second.events.trans first.events, second.received.trans first.received,
   second.writeKeys.trans first.writeKeys, second.ccs.trans first.ccs,
   by rw [first.input, second.input, List.append_assoc], second.output.trans first.output⟩

/-- In the encrypted epoch the tail proof starts at the exact next
sequence number. A skipped compatibility record does not advance it. -/
public inductive ReadStep : Option TrafficKeys → Option TrafficKeys → Bytes → Bytes → Prop where
  | clear {raw bytes : Bytes} (clear : ClearRecords raw bytes) : ReadStep none none raw bytes
  | secure {secret : Secret} {seq next : Nat} {raw bytes : Bytes}
      (small : seq < 2^64) (bounded : next < 2^64)
      (step : ∀ more msgs, ProtectedRecords secret next more msgs →
        ProtectedRecords secret seq (raw ++ more) (bytes ++ msgs)) :
      ReadStep (some ⟨secret, UInt64.ofNat seq⟩) (some ⟨secret, UInt64.ofNat next⟩) raw bytes

public theorem ReadStep.refl (k : Option TrafficKeys) : ReadStep k k [] [] := by
  cases k with
  | none => exact .clear .nil
  | some k =>
    obtain ⟨secret, seq⟩ := k
    have bound : seq.toNat < 2^64 := seq.toNat_lt
    simpa using ReadStep.secure (secret := secret) (raw := []) (bytes := []) bound bound
      (fun _ _ tail => tail)

end TlsAuthentication.Targets.Recorder
