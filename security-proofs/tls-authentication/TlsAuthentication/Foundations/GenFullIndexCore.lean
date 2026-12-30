module

public import TlsAuthentication.Foundations.DrawPath
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp

/-!
# Finding the first receipt that asks the host for randomness

Examine each draw only up to its first host operation. The generator
uses only random-byte calls. A successful draw whose random-byte counter
does not advance is therefore a pure computation.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Spec.TlsConn

variable {Ω S : Type} {env : Spec.TlsConn.Env} {g next : Rng} {x : Receipt}
  {host : Spec.Answers} {m start : Recorder.Count}

attribute [local irreducible] Rng.draw

@[expose] public def setupRow (d : Deployment Ω S) (u : Ω) : Fin d.limits.bytesPerPart → UInt8 :=
  fun j => d.host u 0 .randomByte j.val

/-- Zero denotes a trace with no post-setup host read. For served
receipts, a non-pure draw starts with a random-byte request. -/
@[expose] public def firstUse (env : Spec.TlsConn.Env) : Rng → List Receipt → Nat
  | _, [] => 0
  | g, x :: xs =>
    match (g.draw env x.source x.count).run with
    | .pure (some (_,next)) => firstUse env next xs
    | _ => x.part

private theorem pure_of_count {α : Type} {p : Spec.HostComp α} {y : α}
    (only : Recorder.ByteOnly p) (hit : p.runFrom host start = (y,m))
    (zero : m .randomByte = start .randomByte) : p = .pure y := by
  cases only with
  | pure x =>
    have eq : x = y := (Prod.mk.inj hit).1
    rw [eq]
  | @call f _ =>
    have step := ReplayHost.monotone (f (host .randomByte (start .randomByte))) host
      (fun j => if j = .randomByte then start .randomByte + 1 else start j) .randomByte
    rw [Spec.HostComp.runFrom] at hit
    rw [hit] at step
    simp only [↓reduceIte,zero] at step
    omega

public theorem draw_pure {src : RandomSource} {n : Nat} {answer : Bytes}
    (draw : (g.draw env src n).run.runFrom host start = (some (answer,next),m))
    (zero : m .randomByte = start .randomByte) :
    (g.draw env src n).run = .pure (some (answer,next)) :=
  pure_of_count (Recorder.draw_bytes env g src n) draw zero

public theorem firstUse_cons_quiet
    (draw : (g.draw env x.source x.count).run = .pure (some (x.answer,next)))
    (xs : List Receipt) :
    firstUse env g (x :: xs) = firstUse env next xs := by
  rw [firstUse,draw]

public theorem firstUse_cons_active
    (draw : (g.draw env x.source x.count).run.runFrom host (fun _ => 0) = (some (x.answer,next),m))
    (nonzero : m .randomByte ≠ 0) (xs : List Receipt) :
    firstUse env g (x :: xs) = x.part := by
  rw [firstUse]
  split
  · rename_i _ _ pure
    rw [pure,Spec.HostComp.runFrom] at draw
    exact (nonzero (congrFun (Prod.mk.inj draw).2.symm .randomByte)).elim
  · rfl

end TlsAuthentication.Foundations.Generator.Machine
