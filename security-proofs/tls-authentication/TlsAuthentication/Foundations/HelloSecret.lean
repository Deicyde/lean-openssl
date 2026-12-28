module

public import TlsAuthentication.Foundations.ShapeIndependent
public import TlsAuthentication.Foundations.Shape
import all TlsAuthentication.Foundations.Shape
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Wire

/-!
# The effective ClientHello and observed ServerHello determine the read secret

The handshake fields come from the observed clear BIO prefix. Both reads
succeeded, so the record boundary flags agree as well. The negotiated
session is obtained without consuming a trace step, and the subsequent
extensions and optional CertificateRequest preserve its handshake secret.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Composition Experiment

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}

private theorem silent_value {α : Type} {p : ClientComp α} {a : α}
    (h : Runs p t a t') (same : t = t') : p = .pure a := by
  cases h with
  | done => rfl
  | recv _ _ rest | act _ rest =>
    obtain ⟨pre,cut⟩ := rest.suffix
    have len := congrArg List.length same
    rw [List.length_cons,cut,List.length_append] at len
    omega

private theorem incoming_eq {m n : Incoming}
    (fields : m.toHandshake = n.toHandshake) (boundary : m.endsRecord = n.endsRecord) :
    m = n := by
  cases m
  cases n
  cases fields
  cases boundary
  rfl

public theorem Captured.agree_secret_of_hellos (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w')
    (same : ∀ a a' after after', b.Hellos x.config t a after →
      b'.Hellos x.config t' a' after' → a = a') :
    w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret := by
  have fields := h.agree_server_hello h' bio bio'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := h.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg'⟩,_⟩ := h'.2.2.2.2.2.2.1
  obtain ⟨a,s,offered,read,_,next⟩ := neg
  obtain ⟨a',s',offered',read',_,next'⟩ := neg'
  have hello := same _ _ _ _ offered offered'
  have message := incoming_eq fields ((Recorder.hello_boundary read).trans
    (Recorder.hello_boundary read').symm)
  have left := silent_value read rfl
  have right := silent_value read' rfl
  rw [hello,message] at left
  have session : s = s' := ClientComp.pure.inj (left.symm.trans right)
  have key := Recorder.key_eq (b := b) (initial := s) (before := w.before) next
  have key' := Recorder.key_eq (b := b') (initial := s') (before := w'.before) next'
  rw [← key,← key',session]

end TlsAuthentication.Targets
