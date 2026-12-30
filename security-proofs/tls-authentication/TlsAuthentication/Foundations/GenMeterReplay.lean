module

public import TlsAuthentication.Foundations.GenMeterCase
public import TlsAuthentication.Foundations.GenMeterServed
public import TlsAuthentication.Foundations.GenMeterSetup
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.DrawPath
import all TlsAuthentication.Foundations.GenExecQuiet
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Random
import all HostComp
import all Partial

/-! # Replaying every metered draw on one part

Account for the entire setup and every recorded draw on the original
execution. If these charges stay within the reseed interval, the same
draws can all be served from part one after the original setup.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}
open Origins (sessionCost)
open Origins.ShareCases (Mismatch)
open Origins.SessionProduct (law Draw project)
open ServiceMass (Required)
open Spec.Tlsext Spec.Tls13
open Origins.ShareExact (Success)
variable {k i j off : Nat} {x : Draw Ω} {group : NamedGroup} {s : Suite} {f δ : Rat}

variable {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

public theorem local_capture (env : Conditional.Environment d plan en q)
    (limit : q.draws ≤ 65536) (hu : d.law.support u) (meter : ¬ Meter.Overrun d q.draws a u)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w)
    (pref : xs <+: replies t) : LocalDraws d u xs := by
  obtain ⟨g,fee,rs,setup,billed,_,same,_,room,served⟩ :=
    Recorder.captured_draws env hu meter done cap
  have size := Nat.le_trans room limit
  have ok := stable_setup billed (Nat.le_trans (Nat.le_add_right _ _) size)
  exact ⟨g,setup,stable_trace served ok size same pref⟩

public theorem one_part (env : Conditional.Environment d plan en q)
    (limit : q.draws ≤ 65536) (hu : d.law.support u) (meter : ¬ Meter.Overrun d q.draws a u)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w) :
    ∃ g finish, Started d u g ∧ Served d u g 0 0 (offerRow 1 (replies t)) finish := by
  obtain ⟨g,started,quiet⟩ := local_capture env limit hu meter done cap
    (xs := replies t) ⟨[],List.append_nil _⟩
  obtain ⟨finish,run⟩ := quiet_append (d:=d) (v:=u) (i:=0) (k:=1)
    (xs:=replies t) (ys:=[]) (later:=[]) (by decide)
    (Nat.le_trans (by decide) env.cost.depth) (Nat.zero_le _)
    (by rw [List.append_nil]; exact quiet) (fun _ _ _ _ => ⟨_,.nil⟩)
  rw [List.append_nil] at run
  exact ⟨g,finish,started,run⟩

public theorem meter_reproducible (env : Conditional.Environment d plan en q)
    (limit : q.draws ≤ 65536) : Reproducible d en q a := by
  intro u hu meter view last t b w done cap _ xs ys pref
  exact .inr (local_capture env limit hu meter done cap pref)

public theorem calibrated_selection (env : Conditional.Environment d plan en Calibration.resources)
    {groups : List NamedGroup} (fixed : FixedGroups d groups)
    (hx : (law d.law Calibration.resources k).support x)
    (joined : Joined d plan en Calibration.resources a x)
    (remaining : FinalCases d plan en Calibration.resources a x) :
    ∃ i, i < plan.slots ∧ ∃ j, j < 3 ∧ ∃ group ∈ supportedGroups,
      ∃ s, Channel.Offered s ∧
        Active d plan en Calibration.resources a i (offset groups j) group s x :=
  locate env (meter_reproducible env (Nat.le_refl _)) fixed hx joined remaining

end TlsAuthentication.Foundations.Generator.Machine
