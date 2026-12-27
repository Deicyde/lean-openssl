module

public import TlsAuthentication.Foundations.CapturePrefix
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.Messages.Authentication
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Which accepting traces bind the entire wire transcript?

The final ServerHello is processed as a non-retry. The pinned specification
uses only its random field when deciding whether to append it. This file
isolates exactly that wire-decidable exception, including for a retry.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Spec.TlsClient Spec.Tlsext.Presentation
open Witness.Site.Direct Composition Experiment

/-- Test the random field in the body of the *final* ServerHello. The
genuine HelloRetryRequest, if present, is a different message. -/
@[expose] public def Wire.sentinel (b : Wire) : Bool :=
  match decodeField ProtocolVersion b.serverHello.body.items with
  | .ok (_,rest) =>
    match decodeField Random rest with
    | .ok (random,_) => random == helloRetryRequestRandom
    | _ => false
  | _ => false

namespace Recorder
variable {cfg : Config} {b : Wire} {t u : Trace} {offer : Hello} {s : Session}

private theorem random_of_read {fields : HelloFields}
    (read : readHello offer b.serverHello.body.items = .ok fields) :
    b.sentinel = (fields.random == helloRetryRequestRandom) ∧
      ∃ rest, decodeField ProtocolVersion b.serverHello.body.items = .ok (fields.version,rest) := by
  unfold readHello at read
  obtain ⟨⟨version,rest⟩,v,read⟩ := bind_ok read
  obtain ⟨⟨random,more⟩,r,read⟩ := bind_ok read
  repeat' first | obtain ⟨_,_,read⟩ := bind_ok read | split at read
  all_goals
    cases read
    exact ⟨by simp only [Wire.sentinel,v,r],rest,v⟩

private theorem hello_bytes (offered : b.Hellos cfg t offer u) (valid : b.Valid)
    (h : Runs (readServerHello offer b.serverHello) u s u) :
    s.helloTranscript = offeredBytes b s.suite ++
      (if b.sentinel then [] else Wire.bytes b.serverHello.toHandshake) ∧
    (b.sentinel = true → ∃ version rest, version ≠ ProtocolVersion.tls1_2 ∧
      decodeField ProtocolVersion b.serverHello.body.items = .ok (version,rest)) := by
  unfold readServerHello at h
  obtain ⟨fields, _, hf, h⟩ := Runs.bind_iff.mp h
  obtain ⟨read, rfl⟩ := Runs.lift_iff.mp hf
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    cases h
  rename_i ordinary
  split at h
  case' h_2 =>
    obtain ⟨_, _, hshare, _⟩ := Runs.bind_iff.mp h
    cases hshare
  obtain ⟨_, _, hshare, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, rfl⟩ := Runs.pure_iff.mp hshare
  obtain ⟨⟨suite, _⟩, _, hneg, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, rfl⟩ := Runs.lift_iff.mp hneg
  obtain ⟨hellos,eq,pre⟩ := offered_bytes offered valid suite
  rw [eq] at h
  obtain ⟨rfl,_⟩ := Runs.pure_iff.mp h
  obtain ⟨test,rest,version⟩ := random_of_read (b := b) read
  constructor
  · dsimp only
    rw [pre,test,encoded]
  · intro special
    refine ⟨fields.version,rest,?_,version⟩
    intro legacy
    rw [test] at special
    apply ordinary
    simp only [HelloFields.isRetry, identifiesRetry,legacy,beq_iff_eq.mp special,
      beq_self_eq_true,Bool.and_self]

public theorem negotiated_bytes (valid : b.Valid) (h : b.Negotiated cfg t s u) :
    s.helloTranscript = offeredBytes b s.suite ++
      (if b.sentinel then [] else Wire.bytes b.serverHello.toHandshake) ∧
    s.serverMessages = Wire.bytes b.extensions.toHandshake ++
      b.request.toList.flatMap (fun req => Wire.bytes req.toHandshake) ∧
    (b.sentinel = true → ∃ version rest, version ≠ ProtocolVersion.tls1_2 ∧
      decodeField ProtocolVersion b.serverHello.body.items = .ok (version,rest)) := by
  obtain ⟨_,initial,offered,server,_,request⟩ := h
  obtain ⟨hello,version⟩ := hello_bytes offered valid server
  have empty := server.initial_session.1
  cases req : b.request with
  | none =>
    rw [req] at request
    subst s
    refine ⟨hello,?_,version⟩
    simp only [Session.record,empty,encoded,Option.toList_none,List.flatMap_nil,
      List.nil_append,List.append_nil]
  | some m =>
    rw [req] at request
    obtain ⟨_,rfl⟩ := request_recorded request
    refine ⟨hello,?_,version⟩
    simp only [Session.record,empty,encoded,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.nil_append,List.append_nil]

variable {w : Flight}

/-- A successful capture cannot substitute a different checked Certificate,
CertificateVerify or Finished, even when its extractor is unknown. -/
public theorem same_messages (wire : b.Records t)
    (body : w.CheckedAt cfg (fun xs =>
      PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs)) :
    w.certificate = b.certificate ∧ w.signature = b.signature ∧ w.finished = b.finished := by
  let other := { b with certificate := w.certificate, signature := w.signature, finished := w.finished }
  have alt : other.Records t := records_of_checks (b := other) (w := w) (cfg := cfg) body rfl rfl rfl
  have eq := Option.some.inj ((readWire_eq alt).symm.trans (readWire_eq wire))
  exact ⟨congrArg Wire.certificate eq,congrArg Wire.signature eq,congrArg Wire.finished eq⟩

/-- The same private trace also forces the exact result of extraction,
regardless of the recorder used to produce the original capture. -/
public theorem same_extraction (wire : b.Records t)
    (body : w.CheckedAt cfg (fun xs =>
      PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs)) :
    extractFlight t = some (b,w) := by
  obtain ⟨c,v,f⟩ := same_messages wire body
  exact extractFlight_eq wire body c.symm v.symm f.symm

private theorem valid_wire (wire : b.Records t) (run : Runs (handshake cfg) t () []) : b.Valid := by
  obtain ⟨_,_,valid,other,_⟩ := handshake_trace run
  obtain rfl := Option.some.inj ((readWire_eq other).symm.trans (readWire_eq wire))
  exact valid

private theorem extends_server (b : Wire) (suite : Spec.Tls13.Suite) :
    b.helloBytes suite = offeredBytes b suite ++ Wire.bytes b.serverHello.toHandshake := rfl

private theorem omitted_ne (b : Wire) (suite : Spec.Tls13.Suite) :
    offeredBytes b suite ≠ b.helloBytes suite := by
  intro eq
  have len := congrArg List.length eq
  rw [extends_server,List.length_append] at len
  have zero : (Wire.bytes b.serverHello.toHandshake).length = 0 := by omega
  cases zero

/-- Exact classification for the original target, including every cut
through Finished and the protocol's signing context. -/
public theorem binding_iff (wire : b.Records t) (run : Runs (handshake cfg) t () [])
    (body : w.CheckedAt cfg (fun xs =>
      PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs)) :
    b.Binds w ↔ b.sentinel = false := by
  have valid := valid_wire wire run
  obtain ⟨c,v,f⟩ := same_messages wire body
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := body
  obtain ⟨hello,after,_⟩ := negotiated_bytes valid neg
  constructor
  · intro binds
    cases flag : b.sentinel with
    | false => rfl
    | true =>
      rw [flag,ite_eq_left rfl,List.append_nil] at hello
      exact False.elim (omitted_ne _ _ (hello.symm.trans binds.2.2.2.2.1))
  · intro flag
    have before : w.before.helloTranscript = b.helloBytes w.before.suite := by
      rw [hello,flag]
      exact (extends_server _ _).symm
    have previous : w.before.transcript = b.beforeCertificate w.before.suite := by
      rw [Session.transcript,before,after,Wire.beforeCertificate,List.append_assoc]
    obtain ⟨cert,sig,fin⟩ := w.transcripts
    rw [c,encoded,previous] at cert
    have certified : w.certified.transcript = b.throughCertificate w.before.suite := cert
    have signed : w.signedSession.transcript = b.throughSignature w.before.suite := by
      rw [sig,v,encoded,certified]
      rfl
    refine ⟨valid,c,v,f,before,previous,certified,?_,signed,?_⟩
    · rw [Experiment.signedBytes,certified]
      rfl
    · rw [fin,f,encoded,signed]
      rfl

end Recorder

variable {addr : Vector UInt8 4} {r : Recorder} {x : Sample} {v : Observation}
  {last : State} {t : Trace} {b : Wire} {w : Flight}

/-- Every recorder satisfying the original capture predicate must recover
the same private flight from this trace, even on a compromised execution. -/
public theorem Captured.extraction (h : Captured r addr x v last t b w) :
    Recorder.extractFlight t = some (b,w) :=
  Recorder.same_extraction h.2.2.2.2.1 h.2.2.2.2.2.2.1

/-- No unproved transcript or encoding assumption is needed here. -/
public theorem Captured.binding_iff (h : Captured r addr x v last t b w) :
    b.Binds w ↔ b.sentinel = false := by
  obtain ⟨_,_,_,_,wire,run,body,_⟩ := h
  exact Recorder.binding_iff wire run body

/-- In particular a successful omission necessarily involves a legacy version
different from the one that identifies HelloRetryRequest. -/
public theorem Captured.exceptional_version (h : Captured r addr x v last t b w)
    (bad : ¬ b.Binds w) :
    ∃ version rest, version ≠ ProtocolVersion.tls1_2 ∧
      decodeField ProtocolVersion b.serverHello.body.items = .ok (version,rest) := by
  have flag : b.sentinel = true := by
    cases test : b.sentinel
    · exact False.elim (bad (h.binding_iff.mpr test))
    · rfl
  obtain ⟨_,_,_,_,wire,run,body,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := body
  exact (Recorder.negotiated_bytes (Recorder.valid_wire wire run) neg).2.2 flag

namespace Game

variable {Ω S A : Type} (g : Game Ω S A)

/-- Equality of events, prior to taking probabilities. This preserves all
existing acceptance, freshness and tape conditions. -/
public theorem transcript_event (r : Recorder) (a : A) :
    g.AtFlight r a (fun _ _ _ b w => ¬ b.Binds w) =
    g.AtFlight r a (fun _ _ _ b _ => b.sentinel = true) := by
  funext ω
  apply propext
  constructor
  · rintro ⟨v,run,ok,fresh,last,t,b,w,h,bad⟩
    refine ⟨v,run,ok,fresh,last,t,b,w,h,?_⟩
    change b.sentinel = true
    cases test : b.sentinel
    · exact False.elim (bad (h.binding_iff.mpr test))
    · rfl
  · rintro ⟨v,run,ok,fresh,last,t,b,w,h,flag⟩
    refine ⟨v,run,ok,fresh,last,t,b,w,h,?_⟩
    intro binds
    have eq := h.binding_iff.mp binds
    rw [flag] at eq
    cases eq

/-- This is an exact reduction. The probability of the exceptional
accepted message still needs a game-specific upper bound. -/
public theorem transcript_bound_iff (r : Recorder) (e : Budget) :
    g.TranscriptBound r e ↔ ∀ a, g.law.probability
        (g.AtFlight r a (fun _ _ _ b _ => b.sentinel = true)) ≤ e.transcript := by
  unfold TranscriptBound
  simp only [g.transcript_event]

end Game
end TlsAuthentication.Targets
