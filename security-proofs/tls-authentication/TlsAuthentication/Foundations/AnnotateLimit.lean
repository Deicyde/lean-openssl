module

public import TlsAuthentication.Foundations.Tracked
public import TlsAuthentication.Foundations.Shape
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Handshake
import all tls.Connection.State
import all tls.Connection
import all tls.ClientComp
import all tls.Wire
import all Spec
import all Partial

/-!
# The driver limit on the captured certificate message

Each delivered message carries the length check from the original record
driver. A complete recording, including partial reads across calls, therefore
bounds the bytes on which the certificate-offset circuit has to operate.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Composition Experiment

variable {k : Option TrafficKeys} {buf raw : Bytes} {m : Incoming}
  {cfg : Config} {xs : Trace} {b : Wire} {w : Flight}

private theorem bounded {seen : List Rx} (history : Receipt seen k buf raw)
    (mem : Rx.message m ∈ seen) (tag : m.msg_type = HandshakeType.certificate) :
    m.body.items.length ≤ 16384 := by
  induction history with
  | start => cases mem
  | take _ _ _ _ cap ih =>
    rcases List.mem_cons.mp mem with same | prior
    · cases same
      exact cap tag
    · exact ih prior
  | install _ ih | update _ ih =>
    rcases List.mem_cons.mp mem with same | prior
    · contradiction
    · exact ih prior

/-- Every certificate message in the trace passed the driver length test,
including messages assembled from arbitrarily many fragments. -/
public theorem receipt_message_cap (history : Receipt (rx xs) k buf raw)
    (mem : Step.incoming m ∈ xs) (tag : m.msg_type = HandshakeType.certificate) :
    m.body.items.length ≤ 16384 := by
  apply bounded history _ tag
  unfold rx
  exact List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)

/-- In particular the exact Certificate used in validation is bounded. -/
public theorem receipt_cap (history : Receipt (rx xs) k buf raw)
    (path : Runs (handshake cfg) xs () []) (selected : extractFlight xs = some (b,w)) :
    w.certificate.body.items.length ≤ 16384 := by
  obtain ⟨_, _, chosen, _, _, _, _, _, checked⟩ := handshake_extracted path
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (chosen.symm.trans selected))
  obtain ⟨tag, _, _, _, _, _, _, _, _, _, ⟨post, _⟩, _⟩ := checked
  exact receipt_message_cap history (post.suffix.subset List.mem_cons_self) tag

variable {addr : Vector UInt8 4} {ann : Annotation} {x : Sample} {v : Observation}
  {last : State}

private theorem init_total (cfg : Config) (rng : Rng) :
    Total cfg (core {cfg, rng}) [] [] [] :=
  .inl ⟨rfl,rfl,Written.start,show [] = ([] : Trace) ∧ Receipt [] none [] [] from
    ⟨rfl,.start⟩⟩

/-- Only the authentication experiment's command vocabulary is needed.
A second annotation of the same call log cannot change the chosen trace. -/
public theorem captured_cap_of_commands (keep : Advances addr ann (Total x.config))
    (commands : ∀ q ∈ v.log.map Prod.fst, ∃ c : Command, q = c.call)
    (cap : Captured (instrument ann) addr x v last xs b w) :
    w.certificate.body.items.length ≤ 16384 := by
  obtain ⟨⟨start,setup,steps,_⟩,connected,⟨_,init,log⟩,selected,_,path,_⟩ := cap
  obtain rfl := Spec.Partial.done.inj (setup.symm.trans init)
  obtain ⟨rng,rfl⟩ := started (x := x) setup
  have live : last.stage ≠ .failed := by rw [connected]; intro e; cases e
  obtain ⟨trace,taken,added,logged,_,_,total⟩ :=
    keep.plays (s := {cfg := x.config,rng}) (pairs := v.log)
      (init_total x.config rng) steps commands live
  obtain ⟨_,rfl⟩ := logged.unique log
  have stage : (core last).stage = .connected := connected
  rcases total with ok | ⟨_,_,_,shut⟩
  · have phase := ok.phase
    unfold Phase at phase
    rw [stage] at phase
    exact receipt_cap phase.2.2.1 path selected
  · rw [stage] at shut
    contradiction

/-- All supported and unsupported completed executions in the schedule
model satisfy the actual body cap, with no game, assumption on the peer
or implementation-coverage condition. -/
public theorem captured_cap (keep : Advances addr ann (Total x.config))
    (run : Composition.execute (spec addr) x.input = .done v)
    (cap : Captured (instrument ann) addr x v last xs b w) :
    w.certificate.body.items.length ≤ 16384 :=
  captured_cap_of_commands keep
    (Bridge.schedule_calls (p := x.schedule) (past := []) (execute_iff.mp run).1) cap

end TlsAuthentication.Targets.Recorder
