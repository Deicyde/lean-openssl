module

public import TlsAuthentication.Foundations.QueryCongruence
public import TlsAuthentication.Foundations.IndepSign

/-!
# A signature reduction with independently sampled client and server coins

Each circuit fixes the ephemeral tapes and host bytes. Long-term keys and
signing randomness remain inside the original signing game. The statement
allows all supported initial states with the same exposed data.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment Spec.Tlsext
open Spec.TlsConn (spec VerifiedImplementation)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {r : Recorder} {q : Resources} {e : Advantages}

@[expose] public def advice (d : Deployment Ω S) (plan : ServicePlan S) (ω : Ω) : Advice d :=
  (ephemeralTape d plan ω, hostGrid d ω)

@[expose] public def SampledSimulation (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (r : Recorder) : Prop :=
  ∀ (a : d.Attacker) (z : Advice d), ∃ player, Oracle.Eligible (q.limits d.limits.rounds) player ∧
    ∀ ω, d.law.support ω → advice d plan ω = z → ¬ Meter.Overrun d q.draws a ω →
    ∀ v, execute (spec d.address) (d.game.sample a ω).input = .done v →
      (Spec.TlsConn.Call.connect, Spec.TlsConn.Result.ret 1) ∈ v.log →
    ∀ last t b w, Captured r d.address (d.game.sample a ω) v last t b w →
    (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key →
    let s := d.initial ω
    let p := d.publicInput ω
    let result := Oracle.run player (Circuit.initialBits p)
      (query d.server s p (plan.signCoins s) plan.slots) {}
    Mirrors (d.game.log a ω v) result.1 ∧ Copies p w result.2

public theorem sampled_of_simulation (sim : Simulation d plan q r) :
    SampledSimulation d plan q r := by
  intro a _
  obtain ⟨p, eligible, copies⟩ := sim a
  exact ⟨p, eligible, fun ω hw _ => copies ω hw⟩

private theorem entry {u v : Ω} (same : signingTapes d plan u = signingTapes d plan v) :
    ∀ i, i < plan.slots → plan.signCoins (d.initial u) i = plan.signCoins (d.initial v) i := by
  intro i hi
  have eq := congrArg (fun xs => xs[i]?) same
  simpa only [signingTapes, List.getElem?_map, List.getElem?_range, hi, ↓reduceIte,
    Option.map_some, Option.some.injEq] using eq

public theorem sampled_new_or_overrun (reg : Registered d en)
    (coins : IndependentCoins d plan en) (sim : SampledSimulation d plan q r)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) (a : d.Attacker) :
    d.law.probability (fun ω => Meter.Overrun d q.draws a ω ∨
      d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω) ≤
      e.signature + worst d (Meter.Overrun d q.draws) := by
  let player := fun z => Classical.choose (sim a z)
  have ok := fun z => Classical.choose_spec (sim a z)
  let Q := fun z (ω : Ω) => Win d.server (d.initial ω) (d.publicInput ω)
    (plan.signCoins (d.initial ω)) plan.slots (player z)
  have paid : d.law.probability (fun ω => Q (advice d plan ω) ω) ≤ e.signature := by
    refine d.law.selection_bound_of_joint (advice d plan)
      (fun ω => (en.seed ω, signingTapes d plan ω)) _ Q _
      (fun _ _ id => id) (fun z => game _ (ok z).1) coins.sign_grid ?_
    intro z u v hu hv eq
    obtain ⟨seed, tapes⟩ := Prod.mk.inj eq
    exact win_congr reg hu hv seed (entry tapes) (player z)
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr paid)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  intro ω hw within event
  obtain ⟨view, done, yes, fresh, last, t, b, w, cap, allowed, new⟩ := event.resolve_left within
  exact win_of_capture (d := d) (plan := plan) (a := a) (ω := ω) cap fresh allowed new
    ((ok _).2 ω hw rfl within view done yes last t b w cap allowed)

public theorem sampled_signature_bound (reg : Registered d en)
    (coins : IndependentCoins d plan en) (sim : SampledSimulation d plan q r)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) (verified : VerifiedImplementation d.address) :
    d.game.SignatureBound r (budget d verified plan q e) := by
  intro a
  refine Rat.le_trans ?_ (sampled_new_or_overrun (e := e) reg coins sim game a)
  have h := d.law.probability_le_add
    (P := d.game.AtFlight r a fun p h _ b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ ¬ Prior h w)
    (Q := fun ω => Meter.Overrun d q.draws a ω ∨
      d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω)
    (Bad := fun _ => False) (fun ω _ _ ⟨view, done, yes, fresh, last, t, b, w, cap, _, allowed, new⟩ =>
      .inr ⟨view, done, yes, fresh, last, t, b, w, cap, allowed, new⟩)
  rw [d.law.probability_false, Rat.add_zero] at h
  exact h

end TlsAuthentication.Foundations.Signatures
