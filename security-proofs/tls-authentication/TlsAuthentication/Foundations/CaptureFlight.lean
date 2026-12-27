module

public import TlsAuthentication.Foundations.CaptureWire
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.Authentication
import all tls.Wire
import all HostComp
import all Partial

/-!
# Deterministic session and flight extraction

The same untrusted trace decoder works for all profiles. Its input is just
the ordered list of action answers and incoming handshake messages. It
replays the actual key negotiation, recovers the parsed leaf public key
and locates the validation clock. It never sees a server session or log.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.TlsClient Composition Experiment

variable {b : Wire} {cfg : Config} {t u : Trace} {w : Flight}

private def readHellos (b : Wire) (t : Trace) : Option (Hello × Trace) := do
  let (first, tail) ← readFirst (Wire.bytes b.clientHello) t
  match b.retry with
  | none => return (first,tail.drop 2)
  | some (hrr, second) =>
    let .ok (some retry) := readHelloRetryRequest first hrr | none
    let (offer, rest) ← readSecond first retry (Wire.bytes second) (tail.drop 3)
    return (offer, rest.drop 2)

private theorem readHellos_eq {offer : Hello} (h : b.Hellos cfg t offer u) :
    readHellos b t = some (offer,u) := by
  obtain ⟨first,tail,built,casesRetry⟩ := h
  unfold readHellos
  simp only [readFirst_eq built, Option.bind_eq_bind, Option.bind_some]
  cases again : b.retry with
  | none =>
    rw [again] at casesRetry
    obtain ⟨rfl,_,rfl⟩ := casesRetry
    rfl
  | some p =>
    obtain ⟨hrr, second⟩ := p
    rw [again] at casesRetry
    obtain ⟨retry,rest,rfl,requested,replaced⟩ := casesRetry
    simp only [requested,List.drop_succ_cons,List.drop_zero,readSecond_eq replaced,
      Option.bind_some]
    rfl

private def readRequest (initial : Session) (req : Option Incoming) : Option Session :=
  match req with
  | none => some initial
  | some m => (readCertificateRequest initial m).toOption

/-- Replay the ServerHello under the effective private offer, then recover
the session immediately before the received Certificate. -/
public def readSession (b : Wire) (t : Trace) : Option (Session × Trace) := do
  let (offer, after) ← readHellos b t
  let (initial, rest) ← replay (readServerHello offer b.serverHello) after
  let session ← readRequest (initial.record b.extensions) b.request
  return (session, rest.drop (2 + b.request.toList.length))

public theorem readSession_eq {s : Session} (h : b.Negotiated cfg t s u) :
    readSession b t = some (s,u) := by
  obtain ⟨hello,initial,start,handshake,_,req⟩ := h
  have agreed : readRequest (initial.record b.extensions) b.request = some s := by
    cases request : b.request with
    | none =>
      rw [request] at req
      exact congrArg some (Eq.symm req)
    | some m =>
      rw [request] at req
      rw [readRequest, show readCertificateRequest (initial.record b.extensions) m = .ok s
          from req]
      rfl
  unfold readSession
  simp only [readHellos_eq start, Option.bind_eq_bind, Option.bind_some, replay_eq handshake, agreed]
  cases b.request <;> rfl

private def validationClock : Trace → Option Nat
  | .incoming _ :: .action .now n :: _ => some n
  | _ => none

private def leafKey (session : Session) (m : Incoming) : Option Key := do
  let .ok (leaf :: _) := parseServerCertificates session m | none
  Spec.Keys.publicKey leaf.tbsCertificate.subjectPublicKeyInfo

/-- The private extractor has no argument carrying the server's history,
the network strategy, a candidate peer, or even the client's configuration. -/
public def extractFlight (t : Trace) : Option (Wire × Flight) := do
  let b ← readWire t
  let (session, cert) ← readSession b t
  let now ← validationClock cert
  let key ← leafKey session b.certificate
  return (b,⟨session,b.certificate,b.signature,b.finished,key,now⟩)

/-- The recovered secret inputs, clock and leaf key are forced by the trace.
This also covers a retry and an optional client certificate request. -/
public theorem extractFlight_eq (wire : b.Records t)
    (checked : w.CheckedAt cfg (fun xs =>
      PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    (cert : b.certificate = w.certificate) (sig : b.signature = w.signature)
    (fin : b.finished = w.finished) : extractFlight t = some (b,w) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,session⟩,accepted,_⟩ := checked
  obtain ⟨_,_,_,entries,key,_⟩ := accepted
  have leaf : leafKey w.before b.certificate = some w.key := by
    rw [cert, leafKey, entries]
    exact key
  unfold extractFlight
  simp only [readWire_eq wire, Option.bind_eq_bind, Option.bind_some, readSession_eq session,
    validationClock, leaf]
  rw [cert, sig, fin]
  rfl

/-- A call annotation can see only the inputs to that connect. -/
public abbrev Annotation := Vector UInt8 4 → State → Spec.Answers → Trace

/-- All state and API results are provided by the original step. Only a
completed connect may add annotations. All other calls have an empty trace. -/
public def instrument (log : Annotation) : Recorder where
  step addr s q ans :=
    match (Spec.TlsConn.step addr s q).run.run ans with
    | .loops => .loops
    | .done result => .done (result, match q with
      | .connect => log addr s ans
      | _ => [])
  extract := extractFlight

/-- The instrumented API preserves divergence and every terminating result. -/
public theorem instrument_erases (log : Annotation) : (instrument log).Erases := by
  intro addr s q ans
  unfold instrument
  dsimp only
  cases (Spec.TlsConn.step addr s q).run.run ans <;> rfl

end TlsAuthentication.Targets.Recorder
