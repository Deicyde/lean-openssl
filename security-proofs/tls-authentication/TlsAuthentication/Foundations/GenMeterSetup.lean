module

public import TlsAuthentication.Foundations.GenMeterSetupStart
import all TlsAuthentication.Foundations.GenMeterSetupStart
import all TlsAuthentication.Foundations.GenMeterSetupAnchors
import all TlsAuthentication.Foundations.SetupErasure
import all TlsAuthentication.Foundations.Meter
import all TlsAuthentication.Witness.SetupMeter
import all tls.Random
import all HostComp
import all Partial

/-!
# Stability at the end of the actual metered setup

The four fixed draws establish stability at cost 116. Every completed
anchor step preserves it under the final fee bound, without imposing
a fixed anchor type or bounding each anchor by a separate assumption.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Spec Spec.TlsConn Witness.HostUse

namespace SetupProof

attribute [local irreducible] Rng.draw

private theorem after {α β : Type} {host : Answers} {c d e : Count}
    {start mid finish : Rng × Nat} {p : SetupProof.Action α} {f : α → SetupProof.Action β}
    {v : α} {w : β} (lead : Executes host c start p v mid d)
    (allSteps : Executes host c start (p >>= f) w finish e) :
    Executes host d mid (f v) w finish e :=
  (bind_done (x := p.run start) (fun (x,s) => (f x).run s) lead).symm.trans allSteps

private theorem body {env : Env} {host : Answers} {c : Count} {w : Unit} {g : Rng} {fee : Nat}
    (tail : SetupProof.Action Unit) (keep : Keeps (Stable env.now) tail)
    (done : Executes host (fun _ => 0) (Rng.empty,0)
      (do discard (Meter.draw env .publicDrbg 16)
          forIn [:3] PUnit.unit (cookie env)
          tail) w (g,fee) c)
    (room : fee ≤ 65536) : Stable env.now g fee := by
  obtain ⟨r,m,first,s,more,ready⟩ := start env host
  have rest := after first done
  have final := after more rest
  exact (keep final).2 ready room

private theorem finish {env : Env} {host : Answers} {g : Rng} {fee : Nat}
    (tail : SetupProof.Action Unit) (keep : Keeps (Stable env.now) tail)
    (done : (((do discard (Meter.draw env .publicDrbg 16)
                  forIn [:3] PUnit.unit (cookie env)
                  tail : SetupProof.Action Unit).run (Rng.empty,0)) >>=
      fun x => pure x.2).run.run host = .done (g,fee))
    (room : fee ≤ 65536) : Stable env.now g fee := by
  let p : SetupProof.Action Unit := do
    discard (Meter.draw env .publicDrbg 16)
    forIn [:3] PUnit.unit (cookie env)
    tail
  let c := ((p.run (Rng.empty,0) >>= fun x => pure x.2).run.runFrom host (fun _ => 0)).2
  obtain ⟨⟨w,r,n⟩,e,run,endStep⟩ := Meter.split_done (x := p.run (Rng.empty,0))
    (f := fun x => pure x.2) (a := host) (c := fun _ => 0) (e := c) (b := (g,fee))
    (Prod.ext done rfl)
  change (Spec.Partial.done (r,n),e) = (Spec.Partial.done (g,fee),c) at endStep
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Spec.Partial.done.inj (Prod.mk.inj endStep).1)
  exact body tail keep run room

end SetupProof

public theorem stable_setup {env : Env} {cfg : Config} {host : Spec.Answers} {g : Rng} {fee : Nat}
    (done : (Meter.setupDraws env cfg).run.run host = .done (g,fee)) (room : fee ≤ 65536) :
    Stable env.now g fee := by
  let tail : SetupProof.Action Unit := do
    for der in cfg.anchors do
      anchorDecodes (Meter.draw env .privateDrbg) (fun {_} _ => Spec.loops) der
  have step : SetupProof.Next env (Stable env.now) := fun src ok bound =>
    stable_draw src ok bound
  have keep : SetupProof.Keeps (Stable env.now) tail :=
    SetupProof.bind (SetupProof.anchors step cfg.anchors PUnit.unit) (fun _ => SetupProof.ret ())
  exact SetupProof.finish (env := env) (host := host) tail keep done room

end TlsAuthentication.Foundations.Generator.Machine
