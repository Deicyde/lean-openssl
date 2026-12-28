module

public import TlsAuthentication.Foundations.HelloAgree
public import TlsAuthentication.Foundations.SignedAgreementAll
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.OriginsSession
import all TlsAuthentication.Foundations.HelloSecret
import all TlsAuthentication.Targets.Peer
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Connection.State
import all tls.Messages.Session
import all Spec

/-!
# The same peer identifiers for every faithful capture

The argument uses the actual effective offer and the negotiated client
state. It permits different record subdivisions. It requires no assumption
that a matching peer exists or that there is only one.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations Foundations.Origins

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {b b' : Wire} {w w' : Flight} {t t' : Trace}
  {p : PublicInput} {log : History} {id : Nat}

private theorem same_next {s u u' : Session}
    (left : match b.request with
      | none => u = s.record b.extensions
      | some req => readCertificateRequest (s.record b.extensions) req = .ok u)
    (right : match b'.request with
      | none => u' = s.record b'.extensions
      | some req => readCertificateRequest (s.record b'.extensions) req = .ok u')
    (common : CommonMessages b b') : u = u' := by
  have eq := common.request
  cases l : b.request <;> cases r : b'.request <;> simp [l,r] at eq
  · rw [l] at left
    rw [r] at right
    exact left.trans ((congrArg s.record common.extensions).trans right.symm)
  · rw [l] at left
    rw [r] at right
    simp only [common.extensions,eq] at left
    exact Except.ok.inj (left.symm.trans right)

public theorem Captured.agree_before (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    w.before = w'.before := by
  have common := (h.agree_all_messages h' bio bio' (h.agree_secret h' bio bio' limit)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := h.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg'⟩,_⟩ := h'.2.2.2.2.2.2.1
  obtain ⟨a,s,offered,read,_,next⟩ := neg
  obtain ⟨a',s',offered',read',_,next'⟩ := neg'
  have hello := h.agree_hellos h' bio bio' limit offered offered'
  have message := incoming_eq common.server ((Recorder.hello_boundary read).trans
    (Recorder.hello_boundary read').symm)
  have left := silent_value read rfl
  have right := silent_value read' rfl
  rw [hello,message] at left
  have session : s = s' := ClientComp.pure.inj (left.symm.trans right)
  subst s'
  exact same_next (s := s) next next' common

public theorem Captured.agree_signed_session (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    w.signedSession = w'.signedSession ∧ w.finished.toHandshake = w'.finished.toHandshake := by
  obtain ⟨common,sig,fin⟩ := h.agree_all_messages h' bio bio' (h.agree_secret h' bio bio' limit)
  obtain ⟨cert,ver,done⟩ := Recorder.same_messages h.2.2.2.2.1 h.2.2.2.2.2.2.1
  obtain ⟨cert',ver',done'⟩ := Recorder.same_messages h'.2.2.2.2.1 h'.2.2.2.2.2.2.1
  rw [Flight.signedSession,Flight.signedSession,Flight.certified,Flight.certified,
    h.agree_before h' bio bio' limit,cert,cert',ver,ver',done,done',common.certificate,sig,fin]
  exact ⟨rfl,rfl⟩

private theorem copy_match (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    Matches p log last w b id → Matches p log last' w' b' id := by
  have same := h.1.unique h'.1
  obtain ⟨common,sig,fin⟩ := h'.agree_all_messages h bio' bio (h'.agree_secret h bio' bio limit)
  have valid := Recorder.valid_wire h'.2.2.2.2.1 h'.2.2.2.2.2.1
  obtain ⟨signed,finish⟩ := h.agree_signed_session h' bio bio' limit
  unfold Matches Aligned
  rw [same,h.agree_key h',signed,finish]
  rintro ⟨peer,issued,rest⟩
  exact ⟨peer,(common.with_signature sig).issued valid issued fin,rest⟩

public theorem Captured.agree_matches (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    Matches p log last w b id ↔ Matches p log last' w' b' id :=
  ⟨copy_match h h' bio bio' limit,copy_match h' h bio' bio limit⟩

public theorem Captured.agree_peer (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    UniquePeer p log last w b ↔ UniquePeer p log last' w' b' := by
  unfold UniquePeer
  simp only [h.agree_matches h' bio bio' limit]

end TlsAuthentication.Targets
