module

public import TlsAuthentication.Targets.Client
public import tls.Records.Protection
public import tls.Records.Keys
import all tls.Wire

/-! # Relating the selected handshake to the two memory BIO streams -/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Experiment Composition

/-- Header independent of the client's serializer. The rules enforce a two-byte length. -/
@[expose] public def plain (kind : ContentType) (version : UInt16) (body : Bytes) : Bytes :=
  [kind, UInt8.ofNat (version.toNat / 256), UInt8.ofNat version.toNat,
   UInt8.ofNat (body.length / 256), UInt8.ofNat body.length] ++ body

/-- Concatenate only the plaintext handshake fragments. The upstream driver separately
validates versions, alerts, compatibility messages (type 20) and length limits. -/
public inductive ClearRecords : Bytes → Bytes → Prop where
  | nil : ClearRecords [] []
  | handshake {version : UInt16} {body more msgs : Bytes} (size : body.length < 65536)
      (tail : ClearRecords more msgs) :
      ClearRecords (plain ContentType.handshake version body ++ more) (body ++ msgs)
  | other {kind : ContentType} {version : UInt16} {body more msgs : Bytes}
      (allowed : kind = ContentType.alert ∨ kind = 20)
      (size : body.length < 65536) (tail : ClearRecords more msgs) :
      ClearRecords (plain kind version body ++ more) msgs

/-- Start the encrypted epoch at sequence zero. An intervening compatibility CCS
consumes no number. Authenticated alerts consume one, but add no handshake bytes. -/
public inductive ProtectedRecords (secret : Secret) : Nat → Bytes → Bytes → Prop where
  | nil {seq} : ProtectedRecords secret seq [] []
  | ccs {seq more msgs} (tail : ProtectedRecords secret seq more msgs) :
      ProtectedRecords secret seq
        (plain 20 ProtocolVersion.tls1_2 [1] ++ more) msgs
  | record {seq : Nat} {raw more msgs : Bytes} {inner : Spec.Tlsrecord.TLSInnerPlaintext}
      (small : seq < 2^64 - 1)
      (iv : 8 ≤ (TrafficKeys.mk secret 0).iv.length)
      (opened : Spec.Tlsrecord.unprotect secret.suite (TrafficKeys.mk secret 0).key
        (TrafficKeys.mk secret 0).iv iv (UInt64.ofNat seq) raw = .ok inner)
      (allowed : inner.type = ContentType.handshake ∨ inner.type = ContentType.alert)
      (tail : ProtectedRecords secret (seq + 1) more msgs) :
      ProtectedRecords secret seq (raw ++ more)
        ((if inner.type = ContentType.handshake then inner.content else []) ++ msgs)

namespace Wire

@[expose] public def inboundClear (b : Wire) : Bytes :=
  (b.retry.toList.flatMap fun p => bytes p.1.toHandshake) ++ bytes b.serverHello.toHandshake

@[expose] public def outboundClear (b : Wire) : Bytes :=
  bytes b.clientHello ++ b.retry.toList.flatMap fun p => bytes p.2

@[expose] public def encryptedFlight (b : Wire) : Bytes :=
  bytes b.extensions.toHandshake ++
  (b.request.toList.flatMap fun m => bytes m.toHandshake) ++
  bytes b.certificate.toHandshake ++ bytes b.signature.toHandshake ++ bytes b.finished.toHandshake

/-- Keep unread trailing network data and undrained output. There is no requirement
that an adversary deliver the client's final flight to the server. -/
@[expose] public def FromBIO (b : Wire) (v : Observation) (last : State) (w : Flight) : Prop :=
  let fed := v.log.flatMap fun pair => match pair.1 with
    | .bioWrite bs => bs
    | _ => []
  let drained := v.log.flatMap fun pair => match pair with
    | (.bioRead _, .retBytes _ bs) => bs
    | _ => []
  ∃ clear protectedBytes outgoing rest,
    fed = clear ++ protectedBytes ++ last.transport.input ∧
    ClearRecords clear b.inboundClear ∧
    ProtectedRecords w.before.serverHandshakeSecret 0 protectedBytes b.encryptedFlight ∧
    drained ++ last.transport.output = outgoing ++ rest ∧
    ClearRecords outgoing b.outboundClear

end Wire

/-- The record interpretation must follow from the actual instrumented replay,
independently of whether an authorized peer exists. -/
@[expose] public def Game.RecordFaithful {Ω S A : Type} (g : Game Ω S A) (r : Recorder) : Prop :=
  ∀ a ω v sent last t b w, g.law.support ω →
    Composition.execute (spec g.address) (g.sample a ω).input = .done v →
    v.world = some sent → Captured r g.address (g.sample a ω) v last t b w →
    b.FromBIO v last w

end TlsAuthentication.Targets
