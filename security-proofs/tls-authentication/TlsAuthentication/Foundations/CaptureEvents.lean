module

public import TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.CaptureProof
import all tls.Events
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Connection.State
import all tls.ClientComp
import all Spec

/-!
# Uniqueness of the public key reported by a captured handshake

A successful trace contains a single server Certificate. The early event parser
may be more permissive than certificate validation, but it cannot report a
certificate for a different message type. This covers any recorder satisfying
the existing capture obligation, independently of its implementation.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Spec.TlsClient Composition Experiment
open Spec.Tlsext.Presentation

namespace Recorder

private theorem cert_tag {m : Handshake} {cs : List Spec.X509.Certificate}
    (h : parseServerMessage m = .certificate cs) :
    m.msg_type = HandshakeType.certificate := by
  unfold parseServerMessage at h
  dsimp only at h
  split at h
  · cases p : Codec.decodeExact (α := ServerHello) m.body.items <;> rw [p] at h <;> cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · assumption
  split at h
  · cases p : decode (α := SignatureScheme) m.body.items <;> rw [p] at h <;> cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h

private theorem only_cert {t : Trace} {b : Wire} {m : Incoming} (ok : b.Valid)
    (wire : b.Records t) (mem : Step.incoming m ∈ t)
    (tag : m.msg_type = HandshakeType.certificate) : m = b.certificate := by
  obtain ⟨_,retry,sh,ee,req,_,cv,fin,_⟩ := ok
  obtain ⟨_,eq⟩ := wire
  have hit : Step.incoming m ∈ Wire.traffic t := List.mem_filter.mpr ⟨mem,rfl⟩
  rw [eq] at hit
  simp only [Wire.exchanges, List.mem_append, List.mem_cons, Step.incoming.injEq, reduceCtorEq,
    List.not_mem_nil, or_false, false_or, List.mem_flatMap, Option.mem_toList, List.mem_map] at hit

  rcases hit with (((⟨⟨r,k⟩,h,rfl⟩ | rfl | rfl) | ⟨_,h,rfl⟩) | hit | rfl | rfl)
  · exact False.elim ((by decide : HandshakeType.server_hello ≠ HandshakeType.certificate)
      ((retry _ k h).1.symm.trans tag))
  · exact False.elim ((by decide : HandshakeType.server_hello ≠ HandshakeType.certificate)
      (sh.symm.trans tag))
  · exact False.elim ((by decide : HandshakeType.encrypted_extensions ≠ HandshakeType.certificate)
      (ee.symm.trans tag))
  · exact False.elim ((by decide : HandshakeType.certificate_request ≠ HandshakeType.certificate)
      ((req _ h).symm.trans tag))
  · exact hit
  · exact False.elim ((by decide : HandshakeType.certificate_verify ≠ HandshakeType.certificate)
      (cv.symm.trans tag))
  · exact False.elim ((by decide : HandshakeType.finished ≠ HandshakeType.certificate)
      (fin.symm.trans tag))

private theorem unique_event {t : Trace} {b : Wire} {cs : List Spec.X509.Certificate}
    (ok : b.Valid) (wire : b.Records t)
    (seen : Event.serverMessage (.certificate cs) ∈ incomingEvents t) :
    parseServerMessage b.certificate.toHandshake = .certificate cs := by
  obtain ⟨step,mem,parsed⟩ := List.mem_filterMap.mp seen
  cases step with
  | action => cases parsed
  | incoming m =>
    have hs := Event.serverMessage.inj (Option.some.inj parsed)
    have eq := only_cert ok wire mem (cert_tag hs)
    exact eq ▸ hs

/-- The public event projection of a successful run cannot name two keys. -/
public theorem reported_unique {cfg : Config} {t : Trace} {k k' : Key}
    (h : Runs (handshake cfg) t () []) (key : ReportedKey (incomingEvents t) k)
    (key' : ReportedKey (incomingEvents t) k') : k = k' := by
  obtain ⟨_,_,valid,wire,_⟩ := handshake_trace h
  obtain ⟨_,_,seen,parsed⟩ := key
  obtain ⟨_,_,seen',parsed'⟩ := key'
  have eq := (unique_event valid wire seen).symm.trans (unique_event valid wire seen')
  cases eq
  exact Option.some.inj (parsed.symm.trans parsed')

end Recorder

/-- Uniqueness is also true of the observation itself, including all BIO calls. -/
public theorem Captured.reported_unique {addr : Vector UInt8 4} {r : Recorder} {x : Sample}
    {v : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight} {k k' : Key}
    (h : Captured r addr x v last t b w)
    (key : ReportedKey v.events k) (key' : ReportedKey v.events k') : k = k' := by
  obtain ⟨⟨_,_,_,events⟩,_,⟨_,setup,logged⟩,_,_,run,_⟩ := h
  obtain ⟨_,rfl⟩ := Recorder.started (x := x) setup
  rw [← events,logged.events] at key key'
  exact Recorder.reported_unique run key key'

/-- The deterministic structural claim follows for every successful capture,
without extra trust, time or cryptographic assumptions. -/
public theorem Game.reported_unique {Ω S A : Type} (g : Game Ω S A) {r : Recorder}
    (all : g.CaptureAll r) : g.ReportedKeyUnique := by
  intro a ω v sent _ _ support run accepts first second
  obtain ⟨_,_,_,_,captured⟩ := all a ω v sent support run accepts
  exact captured.reported_unique first second

end TlsAuthentication.Targets
