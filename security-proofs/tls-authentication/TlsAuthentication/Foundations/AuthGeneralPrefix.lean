module

public import TlsAuthentication.Foundations.AuthGeneralBody
public import TlsAuthentication.Foundations.Shape
import all TlsAuthentication.Foundations.AuthGeneralBody
import all TlsAuthentication.Foundations.CaptureBinding
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Connection.State
import all Spec

/-!
# Stopping after the first complete Certificate

Once the decoder returns a complete body, neither incomplete records
nor subsequent input can alter it. The clock, validation result,
signing algorithm, CertificateVerify and Finished are unnecessary for
deciding when to stop.
-/

namespace TlsAuthentication.Foundations.Authority.Stream
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

variable {raw more bodyBytes : Bytes} {secret : Secret} {n seq : Nat}

public theorem read_append (secret : Secret) (n seq : Nat) (raw more : Bytes) :
    read secret n seq raw <+: read secret n seq (raw ++ more) := by
  induction n generalizing seq raw with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    match raw with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
      change [] <+: _
      exact List.nil_prefix
    | kind :: a :: b :: hi :: lo :: rest =>
      simp only [List.cons_append,read]
      by_cases short : rest.length < hi.toNat * 256 + lo.toNat
      · rw [ite_eq_left short]
        exact List.nil_prefix
      have full : ¬ (rest ++ more).length < hi.toNat * 256 + lo.toNat := by
        rw [List.length_append]
        omega
      rw [ite_eq_right short,ite_eq_right full,
        List.take_append_of_le_length (Nat.le_of_not_lt short),
        List.drop_append_of_le_length (Nat.le_of_not_lt short)]
      split
      · split
        · exact List.nil_prefix
        · obtain ⟨tail,h⟩ := ih (seq+1) (rest.drop (hi.toNat * 256 + lo.toNat))
          exact ⟨tail,by rw [List.append_assoc,h]⟩
      · exact ih seq _

/-- This parser does not read the CertificateVerify or Finished fields. -/
@[expose] public def certificate (frames : Bytes) : Option Bytes := do
  let (_,rest) ← decode (α := Handshake) frames
  let (first,rest) ← decode (α := Handshake) rest
  let (cert,_) ← if first.msg_type = HandshakeType.certificate_request then
    decode (α := Handshake) rest else some (first,rest)
  if cert.msg_type = HandshakeType.certificate then some cert.body.items else none

private theorem parse_append {m : Handshake} {rest : Bytes}
    (ok : decode (α := Handshake) raw = some (m,rest)) (more : Bytes) :
    decode (α := Handshake) (raw ++ more) = some (m,rest ++ more) := by
  apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
  rw [← (LawfulCodec.decode_eq_some_iff _ _ _).mp ok, List.append_assoc]

public theorem certificate_append (ok : certificate raw = some bodyBytes) (more : Bytes) :
    certificate (raw ++ more) = some bodyBytes := by
  unfold certificate at ok ⊢
  cases one : decode (α := Handshake) raw with
  | none => simp [one] at ok
  | some pair =>
    obtain ⟨m,rest⟩ := pair
    simp only [one,parse_append one more,Option.bind_eq_bind,Option.bind_some] at ok ⊢
    cases two : decode (α := Handshake) rest with
    | none => simp [two] at ok
    | some pair =>
      obtain ⟨next,tail⟩ := pair
      simp only [two,parse_append two more,Option.bind_some] at ok ⊢
      split at ok
      · rename_i request
        rw [ite_eq_left request]
        cases three : decode (α := Handshake) tail with
        | none => simp [three] at ok
        | some third =>
          obtain ⟨last,out⟩ := third
          rw [parse_append three more]
          rw [three] at ok
          exact ok
      · rename_i no
        rw [ite_eq_right no]
        exact ok

@[expose] public def project (secret : Secret) (l : Limits) (raw : Bytes) : Option Bytes :=
  certificate (read secret (turns l) 0 raw)

public theorem project_append {l : Limits} (ok : project secret l raw = some bodyBytes)
    (more : Bytes) : project secret l (raw ++ more) = some bodyBytes := by
  obtain ⟨tail,eq⟩ := read_append secret (turns l) 0 raw more
  rw [project,← eq]
  exact certificate_append ok _

private theorem cert_prefix {b : Wire} {frames : Bytes}
    (valid : b.Valid) (head : b.encryptedFlight <+: frames) :
    certificate frames = some b.certificate.body.items := by
  obtain ⟨more,rfl⟩ := head
  have tag : b.certificate.toHandshake.msg_type = HandshakeType.certificate :=
    valid.2.2.2.2.2.1
  cases req : b.request with
  | none =>
    simp only [Wire.encryptedFlight, req, Option.toList_none, List.flatMap_nil,
      List.append_nil, List.append_assoc, certificate, parse, Option.bind_eq_bind, Option.bind_some,
      tag, show HandshakeType.certificate ≠ HandshakeType.certificate_request by decide, ↓reduceIte]
  | some m =>
    have request : m.toHandshake.msg_type = HandshakeType.certificate_request :=
      valid.2.2.2.2.1 m req
    simp only [Wire.encryptedFlight, req, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, certificate, parse, Option.bind_eq_bind,
      Option.bind_some,request,tag, ↓reduceIte]

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω} {r : Recorder} {a : d.Attacker}
  {v : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight}

public theorem project_capture (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w) :
    project w.before.serverHandshakeSecret d.limits (input v) =
      some w.certificate.body.items := by
  have wire := cap.2.2.2.2.1
  obtain ⟨cert,_,_⟩ := Recorder.same_messages wire cap.2.2.2.2.2.2.1
  rw [cert]
  exact cert_prefix (Recorder.valid_wire wire cap.2.2.2.2.2.1)
    (protected_input records hw done yes cap)

public theorem early_capture (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w)
    (before : raw <+: input v)
    (seen : project w.before.serverHandshakeSecret d.limits raw = some bodyBytes) :
    bodyBytes = w.certificate.body.items := by
  have actual := project_capture records hw done yes cap
  obtain ⟨extra,eq⟩ := before
  rw [← eq,project_append seen] at actual
  exact Option.some.inj actual

end TlsAuthentication.Foundations.Authority.Stream
