module

public import TlsAuthentication.Foundations.CaptureTrace
public import TlsAuthentication.Foundations.ShapeDefs
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.HelloChecks
import all tls.Messages.KeyExchange
import all tls.Messages.Authentication
import all tls.Messages.Session
import all tls.Messages.Extensions
import all tls.Wire

/-! # Both record epochs and their boundaries in a successful handshake -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.TlsClient

variable {cfg : Config} {t u : Trace} {b : Wire} {w : Flight}

private theorem checked_boundary {ch : ClientHello} {retry : Option ServerHello}
    {f : HelloFields} {last : Bool} {share : KeyShareEntry}
    (ok : checkServerHello ch retry last f = .ok share) : last = true := by
  unfold checkServerHello at ok
  dsimp only at ok
  split at ok
  all_goals
    iterate 5 obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, bound, _⟩ := bind_ok ok
    cases last
    · cases bound
    · rfl

public theorem hello_boundary {hello : Hello} {m : Incoming} {s : Session}
    (h : Runs (readServerHello hello m) t s u) : m.endsRecord = true := by
  unfold readServerHello at h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    cases h
  split at h
  · exact checked_boundary (by assumption)
  · obtain ⟨_, _, hshare, _⟩ := Runs.bind_iff.mp h
    cases hshare

private theorem hello_shape {offer : Hello} (h : b.Hellos cfg t offer u) :
    visible t = preludeSteps b ++ visible u := by
  obtain ⟨first,tail,built,retry⟩ := h
  rw [Still.first _ built]
  unfold preludeSteps
  cases again : b.retry with
  | none =>
    rw [again] at retry
    rw [retry.1]
    rfl
  | some pair =>
    obtain ⟨hrr,second⟩ := pair
    rw [again] at retry
    obtain ⟨result,rest,eq,_,sent⟩ := retry
    rw [eq]
    change Step.action (.send [Wire.bytes b.clientHello]) () :: Step.incoming hrr ::
      Step.action .sendChangeCipherSpec () :: visible rest = _
    rw [Still.second _ _ _ sent]
    rfl

private theorem key_eq {before initial : Session}
    (next : match b.request with
      | none => before = initial.record b.extensions
      | some req => readCertificateRequest (initial.record b.extensions) req = .ok before) :
    initial.serverHandshakeSecret = before.serverHandshakeSecret := by
  split at next
  · rw [next]; rfl
  · obtain ⟨_, rfl⟩ := request_recorded next
    rfl

private theorem incoming (m : Incoming) (xs : Trace) :
    visible (.incoming m :: xs) = .incoming m :: visible xs := rfl

private theorem tick (n : Nat) (xs : Trace) :
    visible (.action .now n :: xs) = visible xs := rfl

private theorem install (secret : Secret) (xs : Trace) :
    visible (.action (.setReadKeys secret) () :: xs) =
      .action (.setReadKeys secret) () :: visible xs := rfl

/-- The trace captures the two key epochs even when the initial hello
elicits a retry and the server requests a client certificate. -/
public theorem handshake_shape (run : Runs (handshake cfg) t () [])
    (extract : extractFlight t = some (b,w)) :
    ∃ final : List Bytes,
      visible t = preludeSteps b ++ [.action (.setReadKeys w.before.serverHandshakeSecret) ()] ++
        protectedSteps b ++ [.action .sendChangeCipherSpec (),
          .action (.setWriteKeys w.completed.clientHandshakeSecret) (),
          .action (.send final) (), .action (.setReadKeys w.completed.serverApplicationSecret) (),
          .action (.setWriteKeys w.completed.clientApplicationSecret) ()] ∧
      b.serverHello.endsRecord = true ∧ b.finished.endsRecord = true := by
  obtain ⟨b',w',chosen,_,_,cert,sig,fin,checked⟩ := handshake_extracted run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (extract.symm.trans chosen))
  obtain ⟨_,_,_,endFin,_,_,_,cc,cf,_,⟨_,neg⟩,accept,auth⟩ := checked
  obtain ⟨_,initial,offers,read,_,next⟩ := neg
  refine ⟨cc ++ [cf], ?_, hello_boundary read, fin.symm ▸ endFin⟩
  rw [hello_shape offers]
  have key := key_eq (b := b) (initial := initial) (before := w.before) next
  have keyStep := congrArg (fun k => Step.action (.setReadKeys k) ()) key
  unfold protectedSteps
  cases req : b.request <;> simp only [Option.toList_none, Option.toList_some,
    List.map_nil, List.map_cons, List.nil_append, List.cons_append, install, incoming,
    tick, Still.certificate accept, Still.signature auth, cert, sig, fin, List.append_assoc, keyStep]
  all_goals rfl

end TlsAuthentication.Targets.Recorder
