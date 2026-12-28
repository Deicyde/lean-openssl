module

public import TlsAuthentication.Foundations.SignedAgreementClear
public import TlsAuthentication.Foundations.AuthGeneralOpen
public import TlsAuthentication.Foundations.SessionGeneralFinish
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Targets.Records
import all tls.Messages.Session
import all tls.Connection.State
import all tls.Wire
import all tls.Wire.Presentation
import all Spec

/-!
# Recorder agreement on the signed handshake

The two interpretations can cut records at different positions and leave
different suffixes. With the same server handshake traffic secret they
both yield prefixes of one deterministic scan. The handshake tags separate
CertificateRequest from Certificate, and the codec fixes each message.
No injectivity property of the transcript hash is needed.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations.Origins

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}

private theorem aligned (bio : b.FromBIO v last w) (bio' : b'.FromBIO v last' w')
    (secret : w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret) :
    ∃ u v, b.encryptedFlight ++ u = b'.encryptedFlight ++ v := by
  obtain ⟨c,p,_,_,fed,clear,records,_⟩ := bio
  obtain ⟨c',p',_,_,fed',clear',records',_⟩ := bio'
  rw [secret] at records
  have same := fed.symm.trans fed'
  let n := (c' ++ p' ++ last'.transport.input).length / 5
  obtain ⟨u,hu⟩ := Foundations.Authority.Stream.messages (n := n) clear records
    last.transport.input (by rw [same]; exact Nat.le_refl _)
  obtain ⟨v,hv⟩ := Foundations.Authority.Stream.messages (n := n) clear' records'
    last'.transport.input (Nat.le_refl _)
  rw [same,← hv] at hu
  exact ⟨u,v,hu⟩

private theorem separate {m : Incoming} (valid : b.Valid) (valid' : b'.Valid)
    (req : b'.request = some m) (eq : b.certificate.toHandshake = m.toHandshake) : False := by
  have tag := congrArg Handshake.msg_type eq
  change b.certificate.msg_type = m.msg_type at tag
  rw [valid.2.2.2.2.2.1,valid'.2.2.2.2.1 m req] at tag
  exact (by decide : HandshakeType.certificate ≠ HandshakeType.certificate_request) tag

private theorem protected_messages {u v : Bytes} (valid : b.Valid) (valid' : b'.Valid)
    (eq : b.encryptedFlight ++ u = b'.encryptedFlight ++ v) :
    b.extensions.toHandshake = b'.extensions.toHandshake ∧
    b.request.map Incoming.toHandshake = b'.request.map Incoming.toHandshake ∧
    b.certificate.toHandshake = b'.certificate.toHandshake ∧
    b.signature.toHandshake = b'.signature.toHandshake ∧
    b.finished.toHandshake = b'.finished.toHandshake := by
  simp only [Wire.encryptedFlight,List.append_assoc] at eq
  obtain ⟨exts,tail⟩ := split_message eq
  refine ⟨exts,?_⟩
  cases left : b.request <;> cases right : b'.request <;>
    simp only [left,right,Option.toList_none,Option.toList_some,List.flatMap_nil,
      List.flatMap_cons,List.nil_append,List.append_nil] at tail
  · obtain ⟨cert,tail⟩ := split_message tail
    obtain ⟨sig,tail⟩ := split_message tail
    exact ⟨rfl,cert,sig,(split_message tail).1⟩
  · exact (separate valid valid' right (split_message tail).1).elim
  · exact (separate valid' valid left (split_message tail.symm).1).elim
  · obtain ⟨request,tail⟩ := split_message tail
    obtain ⟨cert,tail⟩ := split_message tail
    obtain ⟨sig,tail⟩ := split_message tail
    exact ⟨congrArg some request,cert,sig,(split_message tail).1⟩

public theorem Captured.agree_messages (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (bound : b.Binds w) (bound' : b'.Binds w')
    (secret : w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret) :
    CommonMessages b b' ∧ b.signature.toHandshake = b'.signature.toHandshake ∧
      b.finished.toHandshake = b'.finished.toHandshake := by
  obtain ⟨_,_,eq⟩ := aligned bio bio' secret
  obtain ⟨exts,req,cert,sig,fin⟩ := protected_messages bound.1 bound'.1 eq
  exact ⟨⟨h.agree_offer h' bio bio',h.agree_retry h' bio bio',
    h.agree_server_hello h' bio bio',exts,req,cert⟩,sig,fin⟩

public theorem Captured.agree_signedBytes (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (bound : b.Binds w) (bound' : b'.Binds w')
    (secret : w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret) :
    Experiment.signedBytes w = Experiment.signedBytes w' := by
  have messages := (h.agree_messages h' bio bio' bound bound' secret).1
  have suite : w.before.suite = w'.before.suite := congrArg Secret.suite secret
  rw [bound.2.2.2.2.2.2.2.1,bound'.2.2.2.2.2.2.2.1,Wire.signedBytes,Wire.signedBytes,
    suite,messages.through]

end TlsAuthentication.Targets
