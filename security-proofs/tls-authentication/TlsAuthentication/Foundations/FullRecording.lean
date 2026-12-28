module

public import TlsAuthentication.Foundations.Causal
public import TlsAuthentication.Foundations.TrackContinue
public import TlsAuthentication.Foundations.ShapeFinish
public import TlsAuthentication.Foundations.ShapeDrain
public import TlsAuthentication.Foundations.AnnotateLimit
import all tls.Connection.State
import all tls.Records.Protection
import all tls.Client

/-!
# Recording all first connections of the original client

A single annotation is fixed for every address and configuration. Its
existence follows from the actual driver transitions, without a service
history, successful sample, or any computational assumption.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Foundations

public theorem all_advances :
    ∃ ann, ∀ addr cfg, Advances addr ann (Total cfg) :=
  advances_of_continue (fun pre run => continue_effect drain_effect pre run)

/-- The same annotation on every input, selected solely from the per-call
semantics. Extraction from the resulting trace is the fixed decoder. -/
public noncomputable def actual : Annotation := causal

public theorem actual_advances (addr : Vector UInt8 4) (cfg : Config) :
    Advances addr actual (Total cfg) :=
  causal_advances addr cfg

public theorem finish_total {cfg : Config} (frame : firstHelloSize cfg ≤ 2^14) :
    Finishes cfg (Total cfg) := by
  intro s xs raw out state connected
  rcases state with tracked | ⟨_, _, r, suspended⟩
  · have phase := tracked.phase
    unfold Phase at phase
    rw [show (core s).stage = .connected from connected] at phase
    obtain ⟨run, _, reads, keys⟩ := phase
    refine ⟨run, ?_⟩
    intro b w extract
    obtain ⟨read, write⟩ := keys b w extract
    obtain ⟨_, shape, hello, finished⟩ := handshake_shape run extract
    obtain ⟨clear, protectedBytes, eq, left, right⟩ := reads.finish shape hello finished
    obtain ⟨outgoing, rest, sent, contents⟩ := tracked.written.finish run extract frame
    exact ⟨read, write, clear, protectedBytes, outgoing, rest, eq, left, right, sent, contents⟩
  · change s.stage = .handshake r at suspended
    rw [connected] at suspended
    contradiction

public theorem driver_induction (addr : Vector UInt8 4) (cfg : Config)
    (frame : firstHelloSize cfg ≤ 2^14) :
    Induction addr cfg actual (Total cfg) := by
  refine ⟨?_, actual_advances addr cfg, finish_total frame⟩
  intro rng
  exact .inl ⟨rfl, rfl, .start, rfl, .start⟩

public theorem actual_recording {Ω S : Type} (d : Deployment Ω S)
    (clock : d.game.Clock) (frame : FramingSafe d) : Recording d (instrument actual) :=
  recording_of_induction d clock actual fun ω hw =>
    ⟨Total _, driver_induction d.address _ (frame ω hw)⟩

end TlsAuthentication.Targets.Recorder

namespace TlsAuthentication.Conditional
open Targets Foundations

/-- The original recording obligation, for every deployment. -/
public theorem recording {Ω S : Type} (d : Deployment Ω S)
    (hClock : d.game.Clock) (hFrame : FramingSafe d) :
    ∃ r, Recording d r :=
  ⟨Recorder.instrument Recorder.actual, Recorder.actual_recording d hClock hFrame⟩

end TlsAuthentication.Conditional
