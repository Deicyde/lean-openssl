module

public import TlsAuthentication.Foundations.GenFullInitAnchors
public import TlsAuthentication.Foundations.GeneratorSetup
import all TlsAuthentication.Foundations.GenFullInitAnchors
import all TlsAuthentication.Foundations.GenMeterCore
import all TlsAuthentication.Foundations.GenMeterSetup
import all TlsAuthentication.Foundations.GenMeterSetupStart
import all TlsAuthentication.Foundations.GenMeterSetupAnchors
import all TlsAuthentication.Foundations.SetupErasure
import all TlsAuthentication.Foundations.Meter
import all TlsAuthentication.Witness.UniformRngCore
import all tls.Random
import all HostComp
import all Partial

/-!
# Population after completed generator setup

The initial ticket and three cookies populate all three slots. Completion
of the remaining setup preserves them, irrespective of the final fee.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Spec Spec.TlsConn

public theorem Stable.populated {now fee : Nat} {g : Rng} (stable : Stable now g fee) :
    Populated g := by
  obtain ⟨_,_,_,_,_,rfl,_,_⟩ := stable
  exact ⟨Option.some_ne_none _,Option.some_ne_none _,Option.some_ne_none _⟩

attribute [local irreducible] Rng.draw

public theorem populated_meter_setup {env : Env} {cfg : Config} {host : Answers} {g : Rng}
    {fee : Nat} (done : (Meter.setupDraws env cfg).run.run host = .done (g,fee)) :
    Populated g := by
  let tail : SetupProof.Action Unit := do
    for der in cfg.anchors do
      anchorDecodes (Meter.draw env .privateDrbg) (fun {_} _ => Spec.loops) der
  have keep : FullSetup.Keeps tail :=
    FullSetup.bind (FullSetup.anchors env cfg.anchors PUnit.unit) (fun _ => FullSetup.ret ())
  let p : SetupProof.Action Unit := do
    discard (Meter.draw env .publicDrbg 16)
    forIn [:3] PUnit.unit (SetupProof.cookie env)
    tail
  let c := ((p.run (Rng.empty,0) >>= fun x => pure x.2).run.runFrom host (fun _ => 0)).2
  obtain ⟨⟨w,r,n⟩,e,run,endStep⟩ := Meter.split_done (x := p.run (Rng.empty,0))
    (f := fun x => pure x.2) (a := host) (c := fun _ => 0) (e := c) (b := (g,fee))
    (Prod.ext done rfl)
  change (Spec.Partial.done (r,n),e) = (Spec.Partial.done (g,fee),c) at endStep
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Spec.Partial.done.inj (Prod.mk.inj endStep).1)
  obtain ⟨_,_,first,_,more,ready⟩ := SetupProof.start env host
  have rest := SetupProof.after (f := fun _ => do
    forIn [:3] PUnit.unit (SetupProof.cookie env)
    tail) first run
  have final := SetupProof.after (f := fun _ => tail) more rest
  exact keep final ready.populated

public theorem populated_setup {env : Env} {cfg : Config} {host : Answers} {g : Rng}
    (done : (Rng.setup env cfg).run.run host = .done g) : Populated g := by
  obtain ⟨_,_,meter⟩ := Meter.setup_erasure env cfg host done
  exact populated_meter_setup meter

public theorem populated_client_setup {addr : Vector UInt8 4} {cfg : Config} {host : Answers}
    {s : Spec.TlsConn.State} (done : (setup addr cfg).run.run host = .done s) :
    Populated s.rng :=
  populated_setup (setup_rng done)

end TlsAuthentication.Foundations.Generator.Machine
