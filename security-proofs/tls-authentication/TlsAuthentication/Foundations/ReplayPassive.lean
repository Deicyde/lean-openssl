module

public import TlsAuthentication.Foundations.CaptureRun
import all Spec
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all HostComp
import all Partial

/-! # Host independence of passive calls in the reference TLS driver -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment Witness

/-- Feeding, draining and error inspection return the same complete state
and reply for arbitrary host answers, including on partial or empty reads. -/
public theorem passive_same (addr : Vector UInt8 4) (s : State) (q : Command)
    (other : q ≠ .connect) (a b : Spec.Answers) :
    (Spec.TlsConn.step addr s q.call).run.run a =
      (Spec.TlsConn.step addr s q.call).run.run b := by
  change stepAt (spec addr) (fun _ => a) 0 s q.call =
    stepAt (spec addr) (fun _ => b) 0 s q.call
  cases q with
  | connect => exact (other rfl).elim
  | getError _ => rfl
  | feed bs => rw [Command.call, Bio.feed, Bio.feed]
  | drain n =>
    rw [Command.call]
    cases n with
    | zero => rw [Bio.drain_zero, Bio.drain_zero]
    | succ n =>
      by_cases empty : s.transport.output = []
      · rw [Bio.read_empty _ _ _ _ _ empty, Bio.read_empty _ _ _ _ _ empty]
      · rw [Bio.read_nonempty _ _ _ _ _ empty, Bio.read_nonempty _ _ _ _ _ empty]

end TlsAuthentication.Targets.Recorder
