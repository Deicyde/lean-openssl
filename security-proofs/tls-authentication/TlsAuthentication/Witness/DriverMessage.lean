module
public import TlsAuthentication.Witness.DriverLoop
import all TlsAuthentication.Witness.DriverLoop
import all tls.WireTheorems
import all tls.Events
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Keys
import all tls.Records.Input
import all tls.Records.Output
import all tls.ClientComp
import all tls.Client
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Random
import all HostComp
import all Partial
import Init.Data.Range.Lemmas

/-! # From each complete record to the corresponding protocol continuation -/
namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

/-- Exact state at a message boundary, after ServerHello. -/
@[expose] public def atBoundary (cfg : Config) (g : Rng) (es : List Event)
    (rest : Bytes) (keys : Option TrafficKeys) (stage : Stage) : Client :=
  { cfg, rng := g, events := es, stage, transport.input := rest,
    records := {readKeys := keys, version := ProtocolVersion.tls1_2, receivedRecord := true} }

@[expose] public def report (msg : Incoming) : Event :=
  .serverMessage (parseServerMessage msg.toHandshake)

public def Fits (m : Incoming) : Prop :=
  m.endsRecord = true ∧ (Wire.bytes m.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength ∧
  ∃ limit, messageLimits.lookup m.msg_type = some limit ∧
    let n := m.body.items.length
    (UInt8.ofNat (n / 65536)).toNat * 65536 + (UInt8.ofNat (n / 256)).toNat * 256 +
      (UInt8.ofNat n).toNat ≤ limit

private theorem split_one {r : Receiver} {x : Incoming}
    (ok : x.msg_type ∈ r.types) (fits : Fits x) :
    splitMessage r.types (Wire.bytes x.toHandshake) = .ok (some (x.toHandshake,[])) := by
  have code : decode (α := Spec.Tlsext.Handshake) (Wire.bytes x.toHandshake) =
      some (x.toHandshake,[]) := by
    apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
    rw [Direct.encoded,List.append_nil]
  obtain ⟨_,_,limit,look,le⟩ := fits
  have has := List.contains_iff_mem.mpr ok
  unfold splitMessage
  simp only [Wire.bytes, Wire.frame, List.cons_append, List.nil_append] at code ⊢
  simp only [has,↓reduceIte,look, Nat.not_lt.mpr le, code]
  rfl

variable {cfg : Config} {g : Rng} {r : Receiver} {x : Incoming} {es : List Event}
  {rest : Bytes} {keys : Option TrafficKeys} {t : Client}

@[expose] public def buffered (cfg : Config) (g : Rng) (es : List Event)
    (rest : Bytes) (keys : Option TrafficKeys) (r : Receiver) (x : Incoming) : Client :=
  { atBoundary cfg g es rest keys (.handshake r) with
    received.handshakeBytes := Wire.bytes x.toHandshake }

private theorem next_one (ok : x.msg_type ∈ r.types) (fits : Fits x) :
    Effect (nextMessage r.types) (buffered cfg g es rest keys r x) (some x)
      (atBoundary cfg g es rest keys (.handshake r)) := by
  have short : ¬(Wire.bytes x.toHandshake).length < 4 := by simp [Wire.bytes,Wire.frame]
  have parse := split_one ok fits
  have same : ({toHandshake := x.toHandshake, endsRecord := true} : Incoming) = x := by
    rw [← fits.1]
  unfold nextMessage
  refine Effect.bind Effect.get ?_
  simp only [buffered,atBoundary,short,decide_false,Bool.false_or,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,parse,List.isEmpty_nil,same]
  rfl

public theorem pump (ok : x.msg_type ∈ r.types) (fits : Fits x)
    (resumeStep : Effect (resume (r.resume x))
      (atBoundary cfg g (es ++ [report x]) rest keys (.handshake r)) () t)
    (empty : t.received.handshakeBytes = [])
    (stage : t.stage = .connected ∨ ∃ q, t.stage = .handshake q) :
    Effect drainMessages (buffered cfg g es rest keys r x) () t := by
  apply drain_one
  · simp [buffered,Wire.bytes,Wire.frame]
  · unfold receiveMessage
    refine Effect.bind Effect.get ?_
    dsimp only [buffered,atBoundary,Stage.receiver?]
    refine Effect.bind (next_one (cfg := cfg) (g := g) (es := es) (rest := rest) (keys := keys) ok fits) ?_
    dsimp only
    refine Effect.bind (a := ()) (m := atBoundary cfg g (es ++ [report x]) rest keys (.handshake r)) (by rfl) ?_
    exact Effect.bind resumeStep (by rfl)
  · unfold receiveMessage
    refine Effect.bind Effect.get ?_
    rcases stage with complete | ⟨q,pending⟩
    · rw [complete]
      dsimp only [Stage.receiver?]
      refine Effect.bind (a := none) (m := t) ?_ (by rfl)
      unfold nextMessage
      refine Effect.bind Effect.get ?_
      simp only [empty, List.length_nil, show decide (0 < 4) = true by decide,
        Bool.true_or, ↓reduceIte]
      rfl
    · rw [pending]
      dsimp only [Stage.receiver?]
      refine Effect.bind (a := none) (m := t) ?_ (by rfl)
      unfold nextMessage
      refine Effect.bind Effect.get ?_
      simp only [empty, List.length_nil, show decide (0 < 4) = true by decide,
        Bool.true_or, ↓reduceIte]
      rfl

end TlsAuthentication.Witness.Site.Driver
