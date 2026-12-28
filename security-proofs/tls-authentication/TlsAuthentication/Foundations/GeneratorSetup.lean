module

public import TlsAuthentication.Foundations.ReplaySetup
import all TlsAuthentication.Foundations.ReplaySetup
import all TlsAuthentication.Foundations.AnnotateClock
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all HostComp
import all Partial

/-!
# Agreement of reference initialization and the generator experiment

The reference setup samples the time before starting the RNG. This changes
the clock counter alone. All requests inside RNG setup are for random bytes,
so the generator experiment starts with exactly the same RNG state.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets.Recorder Spec Spec.TlsConn

private def afterClock : Count := fun op => if op = .clock then 1 else 0

private theorem now_result {α : Type} (start : Nat → PartialComp α) (a : Answers) :
    ((liftM HostComp.now : PartialComp Nat) >>= start).run.run a =
      ((start (a .clock 0 / 10^9)).run.runFrom a afterClock).1 := rfl

private theorem finish_result {α β : Type} {a : Answers} {n : Count} (p : PartialComp α)
    (f : α → β) {y : β}
    (done : ((p >>= fun x => pure (f x)).run.runFrom a n).1 = .done y) :
    ∃ x, (p.run.runFrom a n).1 = .done x ∧ f x = y := by
  let z := (p >>= fun x => pure (f x)).run.runFrom a n
  have full : z = (.done y, z.2) := Prod.ext done rfl
  obtain ⟨x, i, hx, rest⟩ := split_at (p := p) (f := fun x => pure (f x)) full
  exact ⟨x, congrArg Prod.fst hx, Partial.done.inj (congrArg Prod.fst rest)⟩

public theorem setup_rng {addr : Vector UInt8 4} {cfg : Config} {a : Spec.Answers}
    {s : Spec.TlsConn.State}
    (done : (Spec.TlsConn.setup addr cfg).run.run a = .done s) :
    (Rng.setup ⟨addr, a .clock 0 / 10^9⟩ cfg).run.run a = .done s.rng := by
  unfold Spec.TlsConn.setup at done
  rw [now_result] at done
  let env : Env := ⟨addr, a .clock 0 / 10^9⟩
  obtain ⟨rng, hx, state⟩ := finish_result (Rng.setup env cfg)
    (fun rng => ({cfg, rng} : Spec.TlsConn.State)) done
  have same := ByteOnly.counters (ReplayHost.rng_setup env cfg) a
    (n := fun _ => 0) (m := afterClock) rfl
  have eq : rng = s.rng := congrArg Spec.TlsConn.State.rng state
  exact same.trans (hx.trans (congrArg Partial.done eq))

end TlsAuthentication.Foundations.Generator
