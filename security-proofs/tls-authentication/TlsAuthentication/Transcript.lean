module

public import TlsAuthentication.Execution
public import tls.Messages.Authentication
public import tls.Messages.KeyExchange
import all tls.ClientComp
import all tls.Messages.Authentication
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Wire
import all tls.Wire.Presentation

/-! # Transcript from the accepted ServerHello to the server Certificate -/

namespace TlsAuthentication

open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

/-- The new session has no prior encrypted handshake messages or request context.
The ServerHello handler consumes neither action replies nor further messages. -/
public theorem Runs.initial_session {hello : Hello} {msg : Incoming} {xs ys : Trace} {s : Session}
    (ok : Runs (readServerHello hello msg) xs s ys) :
    s.serverMessages = [] ∧ s.certificateRequest = none ∧ xs = ys := by
  unfold readServerHello at ok
  obtain ⟨_, _, hf, h⟩ := Runs.bind_iff.mp ok
  obtain ⟨_, rfl⟩ := Runs.lift_iff.mp hf
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    cases h
  split at h
  case' h_2 =>
    obtain ⟨_, _, hshare, _⟩ := Runs.bind_iff.mp h
    cases hshare
  obtain ⟨_, _, hshare, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, rfl⟩ := Runs.pure_iff.mp hshare
  obtain ⟨⟨_, _⟩, _, hneg, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, rfl⟩ := Runs.lift_iff.mp hneg
  split at h
  · obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp h
    exact ⟨rfl, rfl, rfl⟩
  · cases h

private theorem after_bind {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, f a = .ok y := by
  cases x with
  | ok a => exact ⟨a, h⟩
  | error e => cases h

public theorem extensions_recorded {s next : Session} {m : Handshake}
    (h : readEncryptedExtensions s m = .ok next) : next = s.record m := by
  unfold readEncryptedExtensions at h
  repeat obtain ⟨_, h⟩ := after_bind h
  cases h
  rfl

public theorem request_recorded {s next : Session} {m : Handshake}
    (h : readCertificateRequest s m = .ok next) :
    ∃ ctx, next = { s.record m with certificateRequest := some ctx } := by
  unfold readCertificateRequest at h
  obtain ⟨⟨ctx, _⟩, h⟩ := after_bind h
  obtain ⟨⟨_, _⟩, h⟩ := after_bind h
  repeat obtain ⟨_, h⟩ := after_bind h
  split at h
  all_goals
    repeat obtain ⟨_, h⟩ := after_bind h
    cases h
    exact ⟨ctx.items, rfl⟩

/-- Events after the ordinary ServerHello and before the server Certificate. -/
@[expose] public def afterHello (initial : Session) (ee : Incoming)
    (request : Option (Incoming × List UInt8)) : Trace :=
  .action (.setReadKeys initial.serverHandshakeSecret) () :: .incoming ee ::
    request.toList.map (fun r => Step.incoming r.1)

/-- The session before Certificate is the accepted ServerHello session extended by exactly
the encoded EncryptedExtensions and optional CertificateRequest in the same trace. The
earlier hello transcript, including any retry rewrite, is taken from the ServerHello
handler. This property does not reconstruct those earlier bytes independently. -/
@[expose] public def PostHello (before : Session) (t xs : Trace) : Prop :=
  ∃ (hello : Hello) (reply ee : Incoming) (initial : Session)
      (request : Option (Incoming × List UInt8)),
    ((.incoming reply :: afterHello initial ee request) ++ xs : Trace) <:+ t ∧
    Runs (readServerHello hello reply) (afterHello initial ee request ++ xs) initial
      (afterHello initial ee request ++ xs) ∧
    reply.msg_type = HandshakeType.server_hello ∧
    ee.msg_type = HandshakeType.encrypted_extensions ∧
    readEncryptedExtensions initial ee = .ok (initial.record ee) ∧
    (∀ m ctx, request = some (m, ctx) →
      m.msg_type = HandshakeType.certificate_request ∧
      readCertificateRequest (initial.record ee) m =
        .ok { (initial.record ee).record m with certificateRequest := some ctx }) ∧
    before = { initial with
      serverMessages := Codec.encode ee.toHandshake ++
        (request.toList.flatMap fun r => Codec.encode r.1.toHandshake)
      certificateRequest := request.map Prod.snd }

public theorem PostHello.suffix {s : Session} {t xs : Trace} (p : PostHello s t xs) :
    xs <:+ t := by
  obtain ⟨_, _, _, _, _, start, _⟩ := p
  exact (List.suffix_append _ _).trans start

/-- Erasing the encrypted message prefix would violate this condition. -/
public theorem PostHello.first_message {s : Session} {t xs : Trace} (p : PostHello s t xs) :
    s.serverMessages.head? = some HandshakeType.encrypted_extensions := by
  obtain ⟨_, _, ee, _, _, _, _, _, tag, _, _, rfl⟩ := p
  exact congrArg some tag

public theorem post_direct {hello : Hello} {reply ee : Incoming} {initial : Session} {t xs : Trace}
    (hs : (.incoming reply :: .action (.setReadKeys initial.serverHandshakeSecret) () ::
      .incoming ee :: xs : Trace) <:+ t)
    (hi : Runs (readServerHello hello reply)
      (.action (.setReadKeys initial.serverHandshakeSecret) () :: .incoming ee :: xs)
      initial (.action (.setReadKeys initial.serverHandshakeSecret) () :: .incoming ee :: xs))
    (replyTag : reply.msg_type = HandshakeType.server_hello)
    (eeTag : ee.msg_type = HandshakeType.encrypted_extensions)
    (accepted : readEncryptedExtensions initial ee = .ok (initial.record ee)) :
    PostHello (initial.record ee) t xs := by
  obtain ⟨msgs, req, _⟩ := hi.initial_session
  refine ⟨hello, reply, ee, initial, none, hs, hi, replyTag, eeTag, accepted, ?_, ?_⟩
  · intro m ctx impossible
    cases impossible
  · simp [Session.record, msgs, req]

public theorem post_requested {hello : Hello} {reply ee m : Incoming} {initial : Session}
    {t xs : Trace} (ctx : List UInt8)
    (hs : (.incoming reply :: .action (.setReadKeys initial.serverHandshakeSecret) () ::
      .incoming ee :: .incoming m :: xs : Trace) <:+ t)
    (hi : Runs (readServerHello hello reply)
      (.action (.setReadKeys initial.serverHandshakeSecret) () :: .incoming ee :: .incoming m :: xs)
      initial (.action (.setReadKeys initial.serverHandshakeSecret) () ::
        .incoming ee :: .incoming m :: xs))
    (replyTag : reply.msg_type = HandshakeType.server_hello)
    (eeTag : ee.msg_type = HandshakeType.encrypted_extensions)
    (reqTag : m.msg_type = HandshakeType.certificate_request)
    (accepted : readEncryptedExtensions initial ee = .ok (initial.record ee))
    (acceptedReq : readCertificateRequest (initial.record ee) m =
      .ok { (initial.record ee).record m with certificateRequest := some ctx }) :
    PostHello { (initial.record ee).record m with certificateRequest := some ctx } t xs := by
  obtain ⟨msgs, _, _⟩ := hi.initial_session
  refine ⟨hello, reply, ee, initial, some (m, ctx), hs, hi, replyTag, eeTag, accepted, ?_, ?_⟩
  · rintro _ _ h
    cases h
    exact ⟨reqTag, acceptedReq⟩
  · simp [Session.record, msgs]

end TlsAuthentication
