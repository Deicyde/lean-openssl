module

public import TlsAuthentication.Foundations.ShapeIndependent
public import TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.ShapeIndependent
import all TlsAuthentication.Foundations.OriginsWire
import TlsAuthentication.Witness.ClientFinish
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Client
import all tls.ClientComp
import all tls.Messages.KeyExchange
import all tls.Events
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Connection.State
import all Spec

/-!
# Recover the clear server messages from the observed client log

Concatenate handshake fragments from the records fed into the input
BIO. The second event fixes whether a retry occurred. Only the first
one or two handshake messages are decoded, so any unread suffix is
permitted. The parser never consults the captured state or wire.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Composition Experiment
open Foundations.Origins

variable {r : Recorder} {addr : Vector UInt8 4} {x : Sample} {v : Observation}
  {last : State} {t : Trace} {b : Wire} {w : Flight}

@[expose] public def readClear : Nat → Bytes → Bytes
  | 0, _ => []
  | n+1, kind :: _ :: _ :: hi :: lo :: rest =>
    let len := hi.toNat * 256 + lo.toNat
    (if kind = ContentType.handshake then rest.take len else []) ++ readClear n (rest.drop len)
  | _+1, _ => []

private theorem scan_eq (fuel : Nat) (data : Bytes) :
    readClear fuel data = scan fuel data := by
  induction fuel generalizing data with
  | zero => rfl
  | succ n ih =>
    match data with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
    | _ :: _ :: _ :: _ :: _ :: _ =>
      rw [readClear,scan,ih]

@[expose] public def clearStream (v : Observation) : Bytes :=
  let fed := v.log.flatMap fun pair => match pair.1 with
    | .bioWrite bs => bs
    | _ => []
  readClear fed.length fed

public theorem clear_stream (bio : b.FromBIO v last w) :
    ∃ rest, clearStream v = b.inboundClear ++ rest := by
  obtain ⟨clear,encrypted,_,_,fed,ok,_⟩ := bio
  have cut : clearStream v = readClear (clear ++ encrypted ++ last.transport.input).length
      (clear ++ encrypted ++ last.transport.input) :=
    congrArg (fun data : Bytes => readClear data.length data) fed
  rw [cut,List.append_assoc,scan_eq]
  exact scan_prefix ok _ _ (by rw [List.length_append]; omega)

private theorem readOne (m : Handshake) (tail : Bytes) :
    decode (α := Handshake) (Wire.bytes m ++ tail) = some (m,tail) := by
  apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
  rw [Witness.Site.Direct.encoded]

@[expose] public def serverMessages (v : Observation) : Option (Option Handshake × Handshake) := do
  let (first,rest) ← decode (α := Handshake) (clearStream v)
  if v.events[1]? = some (.serverMessage .encryptedExtensions) then
    return (none,first)
  else
    let (second,_) ← decode (α := Handshake) rest
    return (some first,second)

public theorem server_messages (cap : Captured r addr x v last t b w)
    (bio : b.FromBIO v last w) :
    serverMessages v =
      some (b.retry.map (fun pair => pair.1.toHandshake), b.serverHello.toHandshake) := by
  obtain ⟨rest,clear⟩ := clear_stream bio
  cases mode : b.retry with
  | none =>
    have direct := cap.direct_iff.mp mode
    simp only [serverMessages,clear,Wire.inboundClear,mode,Option.toList_none,List.flatMap_nil,
      List.nil_append,readOne,direct,↓reduceIte,Bind.bind,Option.bind,Pure.pure,Option.map_none]
  | some pair =>
    have retry : v.events[1]? ≠ some (.serverMessage .encryptedExtensions) := by
      intro eq
      cases mode.symm.trans (cap.direct_iff.mpr eq)
    simp only [serverMessages,clear,Wire.inboundClear,mode,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,readOne,retry,↓reduceIte,
      Bind.bind,Option.bind,Pure.pure,Option.map_some]

/-- The client's retry parser only uses the handshake payload. It is
safe to supply a fixed record-boundary flag when replaying that step. -/
public theorem retry_boundary_free (offer : Hello) (m : Incoming) (boundary : Bool) :
    readHelloRetryRequest offer ⟨m.toHandshake,boundary⟩ = readHelloRetryRequest offer m := by
  unfold readHelloRetryRequest
  rfl

end TlsAuthentication.Targets.Recorder.Progress
