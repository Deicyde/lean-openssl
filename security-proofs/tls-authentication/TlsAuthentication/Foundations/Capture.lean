module

public import TlsAuthentication.Foundations
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# Determinacy and clock consistency of the original TLS capture specification

Each logged chunk uses the same call, state, and host answers on both sides.
Its deterministic successor fixes the next call's arguments, including the
host part. No condition on the server, network, or extracted key is required.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Composition Experiment

namespace Recorder

variable {r : Recorder} {addr : Vector UInt8 4} {host : Spec.Host}
  {i : Nat} {s last last' : State} {log : List (Call × Result)} {t t' : Trace}

/-- Even a recorder with no global erasure proof has a unique logged path. -/
public theorem Logged.unique (u : Logged r addr host i s log last t)
    (v : Logged r addr host i s log last' t') : last = last' ∧ t = t' := by
  induction u generalizing last' t' with
  | nil => cases v; exact ⟨rfl, rfl⟩
  | cons _ traced _ _ _ _ _ ih =>
    cases v with
    | cons _ traced' _ _ _ _ more =>
      rw [traced] at traced'
      cases traced'
      obtain ⟨rfl, rfl⟩ := ih more
      exact ⟨rfl, rfl⟩

/-- Locate the actual host part used by a validation-time action. -/
public theorem Logged.time {n : Nat} (u : Logged r addr host i s log last t)
    (mem : Step.action .now n ∈ t) :
    ∃ j, i ≤ j ∧ j < i + log.length ∧ n = host (j + 1) .clock 0 / 10^9 := by
  induction u with
  | nil => cases mem
  | @cons i s q ans mid chunk tail last rest _ _ _ clock _ _ _ ih =>
    rcases List.mem_append.mp mem with left | right
    · exact ⟨i, Nat.le_refl _, by simp, clock n left⟩
    obtain ⟨j, lo, hi, time⟩ := ih right
    exact ⟨j, by omega, by simp only [List.length_cons]; omega, time⟩

/-- The event stream is the exact projection of the logged chunks. -/
public theorem Logged.events (u : Logged r addr host i s log last t) :
    last.events = s.events ++ incomingEvents t := by
  induction u with
  | nil => exact (List.append_nil _).symm
  | cons _ _ events _ _ _ _ ih =>
    rw [ih, events, List.append_assoc]
    simp only [incomingEvents, List.filterMap_append]

end Recorder

variable {addr : Vector UInt8 4} {x : Sample} {v : Observation} {r : Recorder}
  {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}

/-- Determinism holds pointwise, including on inputs of zero probability. -/
public theorem Captured.unique (u : Captured r addr x v last t b w)
    (u' : Captured r addr x v last' t' b' w') :
    last = last' ∧ t = t' ∧ b = b' ∧ w = w' := by
  obtain ⟨_, _, ⟨start, init, log⟩, out, _⟩ := u
  obtain ⟨_, _, ⟨start', init', log'⟩, out', _⟩ := u'
  rw [init] at init'
  cases init'
  obtain ⟨rfl, rfl⟩ := log.unique log'
  rw [out] at out'
  cases out'
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- It is the validation time of the flight actually extracted from this
same logged trace, even if other accepting executions use different clocks. -/
public theorem Captured.time (u : Captured r addr x v last t b w) :
    ∃ j, j < v.log.length ∧ w.now = x.host (j + 1) .clock 0 / 10^9 := by
  obtain ⟨_, _, ⟨_, _, log⟩, _, _, _, checked, _⟩ := u
  obtain ⟨_, _, _, _, _, cert, _, _, _, _, ⟨post, _⟩, _⟩ := checked
  have mem : Step.action .now w.now ∈ t :=
    post.suffix.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨j, _, hi, time⟩ := log.time mem
  exact ⟨j, by simpa using hi, time⟩

namespace Game
variable {Ω S A : Type} (g : Game Ω S A)

public theorem unique_capture (r : Recorder) : g.UniqueCapture r :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => h.unique h'

public theorem validation_time (r : Recorder) (clock : g.Clock) : g.ValidationTime r := by
  intro a ω v last t b w hw capture
  obtain ⟨j, _, time⟩ := capture.time
  exact time.trans (clock ω hw (j + 1) 0)

end Game
end TlsAuthentication.Targets
