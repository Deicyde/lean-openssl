module

public import TlsAuthentication.Foundations.Randomness
import all tls.Random
import all Spec
import all HostComp
import all Partial

/-!
# Exceptional work in random draws

A short host seed can drive a long sequence of blinding draws. Meter setup
and handshake draws separately from the host's entropy counter. No check for
successful connection, freshness, certificates, or a peer occurs here.
-/

namespace TlsAuthentication.Foundations.Meter
open Targets Composition Spec.TlsConn

/-- Charge one request and its entire requested byte count, even on failure. -/
@[expose] public def draw (env : Env) (src : RandomSource) (n : Nat) :
    StateT (Rng × Nat) Spec.PartialComp (Option Bytes) := fun (rng, spent) => do
  let next := spent + 1 + n
  match ← (rng.draw env src n).run with
  | some (bytes, rng') => return (some bytes, (rng', next))
  | none => return (none, (rng, next))

/-- Replay the same ticket, cookie and anchor-decoding requests as Rng.setup.
The setup simulation proof must justify erasure of the additional counter. -/
@[expose] public def setupDraws (env : Env) (cfg : Config) : Spec.PartialComp (Rng × Nat) := do
  let program : StateT (Rng × Nat) Spec.PartialComp Unit := do
    discard (draw env .publicDrbg 16)
    for _ in [:3] do discard (draw env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (draw env .privateDrbg) (fun {_} _ => Spec.loops) der
  return (← program.run (Rng.empty, 0)).2

@[expose] public def charges (t : Trace) : Nat :=
  (t.map fun e => match e with
    | .action (.draw _ n) _ => 1 + n
    | _ => 0).sum

/-- Score setup exhaustion or an expensive prefix of any completed reference
interaction. Taking the union over erasable, draw-consistent records makes
the charge independent of any particular proof's choice of recorder. Diverging
trials already enter the uncovered mass for implementation transfer. -/
@[expose] public def Overrun {Ω S : Type} (d : Deployment Ω S) (n : Nat)
    (a : d.Attacker) (ω : Ω) : Prop :=
  let p := d.publicInput ω
  let env := Env.mk d.address p.epoch
  let host := d.host ω
  match (setupDraws env p.cfg).run.run (host 0) with
  | .loops => True
  | .done (rng, spent) =>
    n < spent ∨
    ∃ v start pre r last t q,
      Composition.execute (spec d.address) (d.game.sample a ω).input = .done v ∧
      (setup d.address p.cfg).run.run (host 0) = .done start ∧
      start.rng = rng ∧ pre <+: v.log ∧ Recorder.Erases r ∧
      Recorder.Logged r d.address host 0 start pre last t ∧
      Follows (handshake p.cfg) t q ∧ n < spent + charges t

end TlsAuthentication.Foundations.Meter
