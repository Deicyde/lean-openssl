module

public import TlsAuthentication.Foundations.GeneratorCapture
public import TlsAuthentication.Foundations.SetupErasure
import all TlsAuthentication.Foundations.GeneratorDraw
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Connect
import all tls.Random
import all HostComp
import all Partial

/-!
# Replay every draw in a client call

A receipt records the reply for the proof. Only the source, part
and length enter a request. Within a part the oracle keeps the random
byte offset. At a later part the offset starts at zero, including when
a series of intervening calls has asked for no randomness.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Targets.Recorder Spec Spec.TlsConn

public structure Receipt where
  part : Nat
  source : RandomSource
  count : Nat
  answer : Bytes

@[expose] public def Receipt.move (x : Receipt) : Oracle.Move :=
  ⟨if x.source = .publicDrbg then 0 else 1, x.part, List.replicate x.count 0, []⟩

@[expose] public def events (t : Trace) : Trace :=
  t.filterMap fun
    | .action (.draw src n) bs => some (.action (.draw src n) bs)
    | _ => none

@[expose] public def Receipt.event (x : Receipt) : Step :=
  .action (.draw x.source x.count) x.answer

@[expose] public def receipts (k : Nat) (t : Trace) : List Receipt :=
  t.filterMap fun
    | .action (.draw src n) bs => some ⟨k,src,n,bs⟩
    | _ => none

@[expose] public def volume (xs : List Receipt) := (xs.map Receipt.count).sum

public theorem events_append (t u : Trace) : events (t ++ u) = events t ++ events u :=
  List.filterMap_append

public theorem receipts_events (k : Nat) (t : Trace) : (receipts k t).map Receipt.event = events t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | incoming => exact ih
    | action op reply =>
      cases op <;> try exact ih
      exact congrArg (List.cons _) ih

public theorem charge_eq (k : Nat) (t : Trace) :
    (receipts k t).length + volume (receipts k t) = Meter.charges t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | incoming => change _ = 0 + Meter.charges t; rw [Nat.zero_add]; exact ih
    | action op reply =>
      cases op <;> try (change _ = 0 + Meter.charges t; rw [Nat.zero_add]; exact ih)
      rename_i src n
      change (receipts k t).length + 1 + (n + volume (receipts k t)) =
        1 + n + Meter.charges t
      omega

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω}

/-- Legal oracle order and exact host semantics. There are no simulator
or budget hypotheses inside this relation. -/
public inductive Served (d : Deployment Ω S) (ω : Ω) :
    Rng → Nat → Nat → List Receipt → Rng → Prop where
  | nil {g part used} : Served d ω g part used [] g
  | ask {g next last : Rng} {part used : Nat} {x : Receipt} {xs : List Receipt}
      {m : Count} (pos : 0 < x.part) (order : part ≤ x.part) (limit : x.part ≤ d.limits.rounds)
      (draw : (g.draw ⟨d.address,(d.publicInput ω).epoch⟩ x.source x.count).run.runFrom
        (d.host ω x.part) (fun op => if op = .randomByte then
          (if x.part = part then used else 0) else 0) = (some (x.answer,next),m))
      (fits : m .randomByte ≤ d.limits.bytesPerPart)
      (more : Served d ω next x.part (m .randomByte) xs last) :
      Served d ω g part used (x :: xs) last

attribute [local irreducible] Rng.draw

public theorem replay_part {g mid last : Rng} {t : Trace} {start stop : Count}
    {k part used : Nat} {xs : List Receipt}
    (pos : 0 < k) (order : part ≤ k) (limit : k ≤ d.limits.rounds)
    (offset : (if k = part then used else 0) = start .randomByte)
    (ok : (replayDraws ⟨d.address,(d.publicInput ω).epoch⟩ g t).runFrom (d.host ω k) start =
      (some mid,stop))
    (fits : stop .randomByte ≤ d.limits.bytesPerPart)
    (tail : ∀ j, j ≤ k → ∀ u, Served d ω mid j u xs last) :
    Served d ω g part used (receipts k t ++ xs) last := by
  induction t generalizing g part used start with
  | nil =>
    have same : g = mid := Option.some.inj (Prod.mk.inj ok).1
    subst g
    exact tail _ order _
  | cons a t ih =>
    cases a with
    | incoming => exact ih order offset ok
    | action op reply =>
      cases op <;> try exact ih order offset ok
      rename_i src n
      let env : Env := ⟨d.address,(d.publicInput ω).epoch⟩
      let p := (g.draw env src n).run
      let reset := fun op : HostOp => if op = .randomByte then
        (if k = part then used else 0) else 0
      have only : ByteOnly p := draw_bytes env g src n
      have eq : reset .randomByte = start .randomByte := offset
      have count := only.random_count (d.host ω k) eq
      have output := only.counters (d.host ω k) eq
      rw [replayDraws,Connect.host_bind] at ok
      split at ok
      · rename_i bs next draw
        split at ok
        · rename_i same
          have rest : (replayDraws env next t).runFrom (d.host ω k) (p.runFrom (d.host ω k) start).2 =
              (some mid,stop) := ok
          have lower := ReplayHost.monotone (replayDraws env next t) (d.host ω k)
            (p.runFrom (d.host ω k) start).2 .randomByte
          rw [rest] at lower
          have raw : p.runFrom (d.host ω k) reset =
              (some (reply,next),(p.runFrom (d.host ω k) reset).2) :=
            Prod.ext (output.trans (draw.trans (by rw [same]))) rfl
          refine Served.ask (x := ⟨k,src,n,reply⟩) pos order limit raw
            (Nat.le_trans (Nat.le_of_eq count) (Nat.le_trans lower fits)) ?_
          exact ih (Nat.le_refl k) (by rw [ite_eq_left rfl]; exact count) rest
        · cases ok
      · cases ok

end TlsAuthentication.Foundations.Generator
