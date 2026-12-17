module

public import TlsAuthentication.Execution
public import tls.Messages.Authentication
import all tls.Messages.Authentication
import all tls.Messages.Validation
import all tls.ClientComp
import all tls.Messages.Session
import all tls.KeySchedule

/-! # Finished on the server handshake transcript -/

namespace TlsAuthentication

open Spec.TlsConn Spec.Tlsext Spec.TlsClient

/-- Expected Finished body before this message is added to the transcript. -/
@[expose] public def expectedFinished (s : Session) : List UInt8 :=
  (Spec.Tls13.verifyData s.serverHandshakeSecret.suite s.serverHandshakeSecret.secret s.transcript).toList

/-- This is an equivalence, so the handler accepts the expected value as well as rejecting
every other body. The handshake checks the message type and record boundary separately. -/
public theorem finished_iff {s after : Session} {msg : Handshake} :
    verifyServerFinished s msg = .ok after ↔
      msg.body.items = expectedFinished s ∧ after = s.record msg := by
  unfold verifyServerFinished
  dsimp only
  split
  · rename_i hv
    have ok : msg.body.items = expectedFinished s := beq_iff_eq.mp hv
    exact ⟨fun h => ⟨ok, (Except.ok.inj h).symm⟩, fun h => congrArg Except.ok h.2.symm⟩
  · rename_i hv
    constructor
    · intro h
      split at h <;> cases h
    · intro h
      exact (hv (beq_iff_eq.mpr h.1)).elim

public theorem Runs.boundary {m : Incoming} {xs ys : Trace} {u : Unit}
    (h : Runs m.requireEndOfRecord xs u ys) : m.endsRecord = true ∧ xs = ys := by
  unfold Incoming.requireEndOfRecord at h
  split at h
  · exact ⟨by assumption, (Runs.pure_iff.mp h).2⟩
  · cases h

end TlsAuthentication
