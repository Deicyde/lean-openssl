module

public import TlsAuthentication.Targets.Adversary
public import TlsAuthentication.Targets.Peer
import all HostComp
import all Partial

/-! # Client entropy and an honest delivery check for the fixed deployment -/

namespace TlsAuthentication.Targets
open Spec.TlsConn Composition Experiment

/-- Measure the random byte requests in each library call on the actual adaptive
branch. A looping call is the last one on that branch. -/
@[expose] public def stepBudget (i : Implementation) (host : Spec.Host) (l : Limits) :
    Plan Call Result World → Nat → i.State → Prop
  | .stop _, _, _ => True
  | .ask q next, k, st =>
    let (result, counts) := (i.step st q).run.runFrom (host (k + 1)) (fun _ => 0)
    k < l.rounds ∧ counts .randomByte ≤ l.bytesPerPart ∧
    match result with
    | .loops => True
    | .done (st', r) => stepBudget i host l (next r) (k + 1) st'

@[expose] public def usesBudget (i : Implementation) (x : Input) (l : Limits) : Prop :=
  let (result, counts) := (i.setup x.config).run.runFrom (x.host 0) (fun _ => 0)
  counts .randomByte ≤ l.bytesPerPart ∧
  match result with
  | .loops => True
  | .done st => stepBudget i x.host l x.plan 0 st

@[expose] public def drained (h : History) : Bytes :=
  (clientLog h).flatMap fun pair => match pair with
    | (.bioRead _, .retBytes _ bs) => bs
    | _ => []

@[expose] public def fed (h : History) : Bytes :=
  (clientLog h).flatMap fun pair => match pair.1 with
    | .bioWrite bs => bs
    | _ => []

/-- Every network prefix is causal. Neither side receives guessed bytes in
advance of their emission. The relay consults one session and never corrupts. -/
@[expose] public def Relays (id : Nat) (h : History) (v : Observation) : Prop :=
  clientLog h = v.log ∧
  (∀ entry ∈ h, match entry with
    | .input j _ | .output j _ | .finish j _ => j = id
    | .sign op => op.sid = id
    | .client .. => True
    | .corrupt _ => False) ∧
  ∀ pre, pre <+: h → inputFor id pre <+: drained pre ∧ fed pre <+: outputFor id pre

/-- Every byte already passed to the relay has arrived by first success. The
final client flight need not have been drained at this point. -/
@[expose] public def Delivered (h : History) (v : Observation) : Prop :=
  ∃ id, Relays id h v ∧ inputFor id h = drained h ∧ outputFor id h = fed h

namespace Game
variable {Ω S A : Type} (g : Game Ω S A)

/-- Exact joint uniformity of the finite random-byte grid, independent of both
the public initialization and the entire private initial server state. This says
nothing about the distribution of issued keys or server coins within that state. -/
@[expose] public def HostLaw : Prop :=
  let parts := g.limits.rounds + 1
  let width := g.limits.bytesPerPart
  ∀ (tape : Fin parts → Fin width → UInt8) (event : PublicInput → S → Prop),
    g.law.probability (fun ω => event (g.publicInput ω) (g.initial ω) ∧
      ∀ i j, g.host ω i.val .randomByte j.val = tape i j) * (256 : Rat) ^ (parts * width) =
    g.law.probability (fun ω => event (g.publicInput ω) (g.initial ω))

/-- The uniform prefix must suffice. In particular no choice of the host's
unmodelled tail may supply a draw in an actual reference execution. -/
@[expose] public def HostUse : Prop :=
  ∀ a ω, g.law.support ω → usesBudget (spec g.address) (g.sample a ω).input g.limits

end Game
end TlsAuthentication.Targets
