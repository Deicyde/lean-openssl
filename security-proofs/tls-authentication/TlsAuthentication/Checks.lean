module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import TlsAuthentication
import all tls.Wire.Presentation
import all tls.Messages.Session
import all tls.KeySchedule

/-! # Regression checks for the public interface -/

open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation TlsAuthentication

-- The expected Finished fits the wire field and is accepted for every session.
example (s : Session) : ∃ msg : Handshake, msg.msg_type = HandshakeType.finished ∧
    verifyServerFinished s msg = .ok (s.record msg) := by
  have fits : (expectedFinished s).length ≤ 2^24 - 1 := by
    rw [expectedFinished, Vector.length_toList]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le s.serverHandshakeSecret.suite.hashLen_lt (by decide))
  exact ⟨⟨HandshakeType.finished, opaqueOf (expectedFinished s) ⟨Nat.zero_le _, fits⟩⟩,
    rfl, finished_iff.mpr ⟨rfl, rfl⟩⟩

-- A wrong body can never lead to a successful session, even one chosen by the caller.
example (s : Session) (msg : Handshake) (wrong : msg.body.items ≠ expectedFinished s) :
    ¬ ∃ after, verifyServerFinished s msg = .ok after := by
  rintro ⟨_, h⟩
  exact wrong (finished_iff.mp h).1

-- A receive cannot consume a message with the wrong tag.
example (xs ys : Trace) (m : Incoming) (wrong : m.msg_type ≠ HandshakeType.finished) :
    ¬ Runs (ClientComp.receive [HandshakeType.finished]) xs m ys := by
  intro h
  exact wrong (List.mem_singleton.mp (Runs.receive_iff.mp h).1)

-- Keep the public results free of proof holes and additional trust assumptions.
run_cmd do
  for name in [``authentication_checks_required, ``Flight.Checked.rsa, ``Flight.Checked.installed,
      ``certificate_binding, ``Runs.signature_checked, ``Runs.rsa_signature_checked,
      ``finished_iff, ``Runs.bind_iff, ``Flight.transcripts, ``handshake_driver_suffix] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
