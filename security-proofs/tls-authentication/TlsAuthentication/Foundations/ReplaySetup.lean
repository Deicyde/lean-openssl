module

public import TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Foundations.AnnotateClock
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all EcBinary
import all Init.Data.Range.Basic
import all HostComp
import all Partial

/-! # Host answers used during client initialization

Setup reads the clock once, in seconds. All remaining host requests are
random bytes, including the optional decoding work for arbitrary anchors.
A failing draw or a nonterminating branch is preserved on both sides.
-/

namespace TlsAuthentication.Foundations.ReplayHost
open Targets Targets.Recorder Spec Spec.TlsConn

variable {α β : Type}

private theorem byte_only {p : HostComp α} (only : ByteOnly p) (a b : Answers)
    (byte : ∀ i, a .randomByte i = b .randomByte i) (c : HostOp → Nat) :
    p.runFrom a c = p.runFrom b c := by
  induction only generalizing c with
  | pure => rfl
  | call _ ih =>
    rw [HostComp.runFrom, HostComp.runFrom, byte]
    exact ih _ _

private theorem bind_partial {x : PartialComp α} {f : α → PartialComp β}
    (hx : ByteOnly x.run) (hf : ∀ a, ByteOnly (f a).run) :
    ByteOnly (x >>= f).run := by
  change ByteOnly (x.run >>= fun v => match v with
    | .done a => (f a).run
    | .loops => pure .loops)
  apply ByteOnly.bind hx
  rintro (a | _)
  · exact hf a
  · exact .pure _

private abbrev Draw := StateT Rng PartialComp

private def Only (x : Draw α) : Prop := ∀ g, ByteOnly (x.run g).run

private theorem bind_draw {x : Draw α} {f : α → Draw β}
    (hx : Only x) (hf : ∀ a, Only (f a)) : Only (x >>= f) := by
  intro g
  exact bind_partial (x := x.run g) (f := fun (a, g') => (f a).run g') (hx g)
    (fun (a, g') => hf a g')

private theorem unchanged (x : α) : Only (pure x) := fun _ => .pure _

private theorem draw (env : Env) (src : RandomSource) (n : Nat) :
    Only (drawForSetup env src n) := by
  intro g
  let f : Option (Bytes × Rng) → PartialComp (Option Bytes × Rng) := fun
    | some (bs, next) => pure (some bs, next)
    | none => pure (none, g)
  refine bind_partial (x := liftM (g.draw env src n).run) (f := f) ?_ ?_
  · change ByteOnly ((g.draw env src n).run >>= fun a => pure (Partial.done a))
    exact ByteOnly.bind (draw_bytes _ _ _ _) (fun _ => .pure _)
  · rintro (_ | ⟨_, _⟩) <;> exact .pure _

private theorem blinding (env : Env) (c : EcBinary.BinaryCurve) (fuel : Nat) :
    Only (EcBinary.decodeDraws.blinding (drawForSetup env .privateDrbg)
      (fun {_} _ => Spec.loops) c fuel) := by
  induction fuel with
  | zero =>
    rw [EcBinary.decodeDraws.blinding]
    exact fun _ => .pure _
  | succ fuel ih =>
    rw [EcBinary.decodeDraws.blinding]
    apply bind_draw (draw _ _ _)
    rintro (_ | bs)
    · exact unchanged _
    · dsimp only
      split
      · exact ih
      · exact unchanged _

private theorem search (env : Env) (c : EcBinary.BinaryCurve) (fuel : Nat) :
    Only (EcBinary.decodeDraws.search (drawForSetup env .privateDrbg) c fuel) := by
  induction fuel with
  | zero => rw [EcBinary.decodeDraws.search]; exact unchanged _
  | succ fuel ih =>
    rw [EcBinary.decodeDraws.search]
    apply bind_draw (draw _ _ _)
    rintro (_ | bs)
    · exact unchanged _
    · dsimp only
      split
      · exact ih
      · exact unchanged _

private theorem decode (env : Env) (c : EcBinary.BinaryCurve) (bs : Bytes) :
    Only (EcBinary.decodeDraws (drawForSetup env .privateDrbg)
      (fun {_} _ => Spec.loops) c bs) := by
  unfold EcBinary.decodeDraws
  repeat' first | apply search | apply bind_draw (blinding _ _ _) | apply unchanged | dsimp only | split | (intro _)

private theorem anchor (env : Env) (der : Bytes) :
    Only (anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der) := by
  unfold anchorDecodes
  repeat' first | apply decode | apply unchanged | apply bind_draw | dsimp only | split | (intro _)

private theorem discard_draw (env : Env) (src : RandomSource) (n : Nat) :
    Only (discard (drawForSetup env src n)) :=
  bind_draw (draw env src n) (fun _ => unchanged _)

private theorem three (env : Env) :
    Only (forIn [:3] PUnit.unit (fun _ _ => do
      discard (drawForSetup env .privateDrbg 32)
      pure (ForInStep.yield PUnit.unit))) := by
  let f := fun (_ : Nat) (_ : PUnit) => do
    discard (drawForSetup env .privateDrbg 32)
    pure (ForInStep.yield PUnit.unit)
  have loop (fuel i : Nat) (left : fuel + i = 3) (a : PUnit) :
      Only (Std.Legacy.Range.forIn'.loop [:3] (fun i _ => f i) a i
        (by change (i-0)%1 = 0; omega) (Nat.zero_le _)) := by
    induction fuel generalizing i a with
    | zero =>
      have endRange : ¬i < ([:3] : Std.Legacy.Range).stop := by change ¬i < 3; omega
      rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_right endRange]
      exact unchanged _
    | succ n ih =>
      have more : i < ([:3] : Std.Legacy.Range).stop := by change i < 3; omega
      rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_left more]
      refine bind_draw ?_ ?_
      · unfold f
        exact bind_draw (discard_draw _ _ _) (fun _ => unchanged _)
      rintro (stop | next)
      · exact unchanged _
      · exact ih (i+1) (by omega) next
  exact loop 3 0 rfl PUnit.unit

private theorem anchors (env : Env) (ders : List Bytes) (a : PUnit) :
    Only (forIn ders a (fun der _ => do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
      pure (ForInStep.yield PUnit.unit))) := by
  induction ders generalizing a with
  | nil => rw [List.forIn_nil]; exact unchanged _
  | cons d ds ih =>
    rw [List.forIn_cons]
    refine bind_draw (bind_draw (anchor env d) (fun _ => unchanged _)) ?_
    rintro (stop | next)
    · exact unchanged _
    · exact ih next

private theorem rng_setup (env : Env) (cfg : Config) : ByteOnly (Rng.setup env cfg).run := by
  let draws : Draw Unit := do
    discard (drawForSetup env .publicDrbg 16)
    for _ in [:3] do discard (drawForSetup env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
  have ok : Only draws := by
    unfold draws
    refine bind_draw (discard_draw _ _ _) ?_
    intro _
    refine bind_draw (three env) ?_
    intro _
    exact bind_draw (anchors env cfg.anchors _) (fun _ => unchanged _)
  unfold Rng.setup
  exact bind_partial (ok Rng.empty) (fun _ => .pure _)

private theorem after_clock (start : Nat → PartialComp α)
    (ok : ∀ seconds, ByteOnly (start seconds).run) (a b : Answers)
    (byte : ∀ i, a .randomByte i = b .randomByte i)
    (time : a .clock 0 / 10^9 = b .clock 0 / 10^9) :
    ((liftM HostComp.now : PartialComp Nat) >>= start).run.run a =
      ((liftM HostComp.now : PartialComp Nat) >>= start).run.run b := by
  let next : HostOp → Nat := fun op => if op = .clock then 1 else 0
  change ((start (a .clock 0 / 10^9)).run.runFrom a next).1 =
    ((start (b .clock 0 / 10^9)).run.runFrom b next).1
  rw [time, byte_only (ok _) a b byte next]

/-- The initial clock is observed at whole-second resolution. Matching
random bytes suffice for the rest of setup, for every anchor list. -/
public theorem setup_clock (addr : Vector UInt8 4) (cfg : Config) (a b : Answers)
    (byte : ∀ i, a .randomByte i = b .randomByte i)
    (time : a .clock 0 / 10^9 = b .clock 0 / 10^9) :
    (setup addr cfg).run.run a = (setup addr cfg).run.run b := by
  unfold setup
  refine after_clock _ ?_ a b byte time
  intro seconds
  exact bind_partial (rng_setup _ _) (fun _ => .pure _)

end TlsAuthentication.Foundations.ReplayHost
