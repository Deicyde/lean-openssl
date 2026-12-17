module

public import TlsAuthentication.Handshake
public import tls.Connection.Driver
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Keys
import all tls.ClientComp
import all HostComp
import all Partial

/-! # From the last two actions to the connection state -/

namespace TlsAuthentication
open Spec.TlsConn

/-- Follow a finite prefix of the handshake and retain the residual program, even if it
has yet to return a value. As for `Runs`, the trace contains private action replies. -/
public inductive Follows : ClientComp Unit → Trace → ClientComp Unit → Prop where
  | stop {p} : Follows p [] p
  | recv {types next t q} (m : Incoming) (ok : m.msg_type ∈ types)
      (rest : Follows (next m) t q) :
      Follows (.awaitMessage types next) (.incoming m :: t) q
  | act {op : ClientAction} {next t q} (r : op.Result)
      (rest : Follows (next r) t q) :
      Follows (.action op next) (.action op r :: t) q

public theorem Runs.split {p : ClientComp Unit} {pre tail : Trace}
    (h : Runs p (pre ++ tail) () []) : ∃ q, Follows p pre q ∧ Runs q tail () [] := by
  induction pre generalizing p with
  | nil => exact ⟨p, .stop, h⟩
  | cons step pre ih =>
    rw [List.cons_append] at h
    cases h with
    | recv m ok rest =>
      obtain ⟨q, path, hq⟩ := ih rest
      exact ⟨q, .recv m ok path, hq⟩
    | act r rest =>
      obtain ⟨q, path, hq⟩ := ih rest
      exact ⟨q, .act r path, hq⟩

/-- State immediately after the last two key changes, before any post-handshake traffic. -/
@[expose] public def Flight.connected (w : Flight) (st : State) : State :=
  { st with stage := .connected
            records.readKeys := some { secret := w.completed.serverApplicationSecret }
            records.writeKeys := some { secret := w.completed.clientApplicationSecret }
            records.emptyRecords := 0 }

private theorem action_head {op : ClientAction} {reply : op.Result} {p : ClientComp Unit}
    {t : Trace} (h : Runs p (.action op reply :: t) () []) :
    ∃ next, p = .action op next ∧ Runs (next reply) t () [] := by
  cases h with
  | act _ rest => exact ⟨_, rfl, rest⟩

private theorem unit_continuation {next : Unit → ClientComp Unit} {q : ClientComp Unit}
    (h : next () = q) : next = fun _ => q := by
  funext u
  cases u
  exact h

private theorem empty_run {p : ClientComp Unit} (h : Runs p [] () []) :
    p = .pure () := by cases h; rfl

/-- For the final suffix, the actual driver installs both secrets with fresh counters and
enters the connected stage. It needs neither a host reply nor further incoming bytes. -/
public theorem Runs.resume_install {p : ClientComp Unit} {w : Flight}
    (h : Runs p w.install () []) (env : Env) (st : State) :
    ((resume p).run.run env).run st = pure (.ok (), w.connected st) := by
  obtain ⟨read, rfl, rest⟩ := action_head h
  obtain ⟨write, hr, last⟩ := action_head rest
  rw [unit_continuation hr, unit_continuation (empty_run last)]
  rfl

/-- Cut a successful handshake at the point just before the final two key changes.
The prefix uses `Follows`. The suffix is interpreted by the specification's own driver. -/
public theorem handshake_driver_suffix {cfg : Config} {t : Trace}
    (h : Runs (handshake cfg) t () []) :
    ∃ (w : Flight) (pre : Trace) (p : ClientComp Unit),
      w.Checked cfg t ∧ t = pre ++ w.install ∧ Follows (handshake cfg) pre p ∧
      ∀ (env : Env) (st : State),
        ((resume p).run.run env).run st = pure (.ok (), w.connected st) := by
  obtain ⟨w, checked⟩ := authentication_checks_required h
  obtain ⟨pre, eq⟩ := checked.installed
  rw [← eq] at h
  obtain ⟨p, followed, rest⟩ := h.split
  exact ⟨w, pre, p, checked, eq.symm, followed, rest.resume_install⟩

end TlsAuthentication
