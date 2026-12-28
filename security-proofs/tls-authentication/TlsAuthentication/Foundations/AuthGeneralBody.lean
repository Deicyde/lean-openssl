module

public import TlsAuthentication.Foundations.AuthGeneralOpen
public import TlsAuthentication.Foundations.ReplayResidual
import TlsAuthentication.Witness.ClientFinish
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Assembly
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Transcript
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Connection.State
import all tls.Messages.Session
import all Spec

/-!
# Recovering a certificate from the input BIO in a bounded number of record steps

The executable projection handles either form of the server flight. It
does not need the position of the secret-bearing or plaintext records,
the count of accepted messages, the value of the read cursor, the name
or an indicator of whether a CertificateRequest was present.
-/

namespace TlsAuthentication.Foundations.Authority.Stream
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

/-- Read the next pair after EncryptedExtensions and the optional request. -/
@[expose] public def pair (frames : Bytes) : Option (Handshake × Handshake) := do
  let (_,rest) ← decode (α := Handshake) frames
  let (first,rest) ← decode (α := Handshake) rest
  let (cert,rest) ← if first.msg_type = HandshakeType.certificate_request then
    decode (α := Handshake) rest else some (first,rest)
  let (signature,_) ← decode (α := Handshake) rest
  return (cert,signature)

private theorem parse (m : Handshake) (rest : Bytes) :
    decode (α := Handshake) (Wire.bytes m ++ rest) = some (m,rest) := by
  apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
  rw [Witness.Site.Direct.encoded]

public theorem pair_prefix {b : Wire} {frames : Bytes}
    (valid : b.Valid) (head : b.encryptedFlight <+: frames) :
    pair frames = some (b.certificate.toHandshake,b.signature.toHandshake) := by
  obtain ⟨more,rfl⟩ := head
  have no : b.certificate.toHandshake.msg_type ≠ HandshakeType.certificate_request := by
    change b.certificate.msg_type ≠ _
    rw [valid.2.2.2.2.2.1]
    decide
  cases req : b.request with
  | none =>
    simp only [Wire.encryptedFlight, req, Option.toList_none, List.flatMap_nil,
      List.append_nil, List.append_assoc, pair, parse, Option.bind_eq_bind, Option.bind_some,
      no, ↓reduceIte]
    rfl
  | some m =>
    have tag : m.toHandshake.msg_type = HandshakeType.certificate_request :=
      valid.2.2.2.2.1 m req
    simp only [Wire.encryptedFlight, req, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, pair, parse, Option.bind_eq_bind,
      Option.bind_some,tag, ↓reduceIte]
    rfl

@[expose] public def input (v : Observation) : Bytes :=
  v.log.flatMap fun step => feedBytes step.1

/-- The record bound charges 24 bits per attacker-provided byte and
at least five such bytes per scanned record. -/
@[expose] public def turns (l : Limits) : Nat := l.work / 120

@[expose] public def body (l : Limits) (secret : Secret) (raw : Bytes) : Bytes :=
  match pair (read secret (turns l) 0 raw) with
  | none => []
  | some (cert,_) => cert.body.items

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {q : Resources}
  {en : Enrollment Ω} {ω : Ω} {r : Recorder} {a : d.Attacker}
  {v : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight}

public theorem protected_input (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w) :
    b.encryptedFlight <+: read w.before.serverHandshakeSecret (turns d.limits) 0 (input v) := by
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr yes
  obtain ⟨clear,encrypted,_,_,fed,plain,protectedOk,_⟩ :=
    records a ω v sent last t b w hw done world cap
  change input v = clear ++ encrypted ++ last.transport.input at fed
  rw [fed]
  apply messages plain protectedOk
  rw [← fed]
  have limit : (input v).length ≤ d.limits.work / 24 := observed_feed_capacity d a ω done
  unfold turns
  omega

public theorem captured_pair (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w) :
    pair (read w.before.serverHandshakeSecret (turns d.limits) 0 (input v)) =
      some (w.certificate.toHandshake,w.signature.toHandshake) := by
  have wire := cap.2.2.2.2.1
  obtain ⟨cert,signature,_⟩ := Recorder.same_messages wire cap.2.2.2.2.2.2.1
  rw [cert,signature]
  exact pair_prefix (Recorder.valid_wire wire cap.2.2.2.2.2.1)
    (protected_input records hw done yes cap)

public theorem captured_body (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w) :
    body d.limits w.before.serverHandshakeSecret (input v) = w.certificate.body.items := by
  rw [body,captured_pair records hw done yes cap]

end TlsAuthentication.Foundations.Authority.Stream
