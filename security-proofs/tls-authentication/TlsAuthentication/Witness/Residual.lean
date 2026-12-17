module

public import TlsAuthentication.Witness.SetupMeter
public import TlsAuthentication.Witness.Scope
public import TlsAuthentication.Witness.Progress
import all Spec
import all tls.Connection
import all HostComp
import all Partial

/-!
# Exact remaining probability tests after accounting for setup

The setup meter cannot overrun on this profile. In a completed run only
the measured handshake prefix matters. Under a full implementation domain,
the other residual event is reference divergence. The latter equality is
not an assumption about which runs the implementation proof covers.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Composition Calibration Spec.TlsConn
attribute [local irreducible] law bytes key secret credential Meter.setupDraws
  Spec.TlsConn.setup Spec.TlsConn.step

/-- One handshake prefix whose charged output bytes and requests exceed
the part of the 65536-unit draw budget left after setup. -/
@[expose] public def LongPrefix {Ω S : Type} (d : Deployment Ω S) (a : d.Attacker) (ω : Ω) :
    Prop :=
  let p := d.publicInput ω
  let host := d.host ω
  ∃ v start pre r last t q,
    execute (spec d.address) (d.game.sample a ω).input = .done v ∧
    (setup d.address p.cfg).run.run (host 0) = .done start ∧
    pre <+: v.log ∧ Recorder.Erases r ∧ Recorder.Logged r d.address host 0 start pre last t ∧
    Follows (handshake p.cfg) t q ∧ 65420 < Meter.charges t

/-- The threshold is exact for every network program, including interrupted
runs and all trace choices admitted by the original meter. -/
public theorem overrun_iff {Ω S : Type} {d : Deployment Ω S} (a : d.Attacker) (ω : Ω)
    (init : ∃ st, (setup d.address (d.publicInput ω).cfg).run.run (d.host ω 0) = .done st ∧
      (Meter.setupDraws ⟨d.address, (d.publicInput ω).epoch⟩ (d.publicInput ω).cfg).run.run
        (d.host ω 0) = .done (st.rng,116)) :
    Meter.Overrun d resources.draws a ω ↔ LongPrefix d a ω := by
  obtain ⟨st, start, cost⟩ := init
  unfold Meter.Overrun LongPrefix
  dsimp only
  rw [cost]
  dsimp only
  have n : resources.draws = 65536 := rfl
  rw [n]
  constructor
  · rintro (bad | ⟨v, s, pre, r, last, t, q, run, beginStep, _, preOK, erases, log, follow, gt⟩)
    · omega
    · exact ⟨v, s, pre, r, last, t, q, run, beginStep, preOK, erases, log, follow, by omega⟩
  · rintro ⟨v, s, pre, r, last, t, q, run, beginStep, preOK, erases, log, follow, gt⟩
    have same : s = st := Spec.Partial.done.inj (beginStep.symm.trans start)
    exact .inr ⟨v, s, pre, r, last, t, q, run, beginStep, congrArg (·.rng) same,
      preOK, erases, log, follow, by omega⟩

@[expose] public def Plain (issue : Issuer) : Prop :=
  ∀ seed, ∀ der ∈ (profile issue seed).cfg.anchors, HostUse.PlainAnchor der

public theorem setup_ok {issue : Issuer} (plain : Plain issue) (ω : Tape) :
    ∃ st, (setup #v[127,0,0,1] (profile issue ω.1.1).cfg).run.run
        (gridHost epoch ω.2 0) = .done st ∧
      (Meter.setupDraws ⟨#v[127,0,0,1], epoch⟩ (profile issue ω.1.1).cfg).run.run
        (gridHost epoch ω.2 0) = .done (st.rng,116) :=
  HostUse.grid_setup_meter _ _ _ _ (plain _)

variable {issue : Issuer} {r : Responder}
    {v : VerifiedImplementation (deployment issue r).address}

public theorem losses_iff (plain : Plain issue) (domain : Scope.Domain (deployment issue r) v) :
    Losses issue r v ↔
      (∀ a, law.probability (LongPrefix (deployment issue r) a) ≤ allowance) ∧
      (∀ a, law.probability (Scope.Diverges (deployment issue r) a) ≤ allowance) := by
  have meter (a : (deployment issue r).Attacker) :
      law.probability (Meter.Overrun (deployment issue r) resources.draws a) =
        law.probability (LongPrefix (deployment issue r) a) :=
    law.probability_congr fun ω _ => overrun_iff a ω (setup_ok plain ω)
  have outside (a : (deployment issue r).Attacker) :
      law.probability (fun ω => ¬ Covered v ((deployment issue r).game.sample a ω).input) =
        law.probability (Scope.Diverges (deployment issue r) a) := Scope.coverage_eq domain a
  constructor
  · intro h
    exact ⟨fun a => by rw [← meter a]; exact h.draws a,
      fun a => by rw [← outside a]; exact h.outside a⟩
  · intro h
    exact ⟨fun a => by rw [meter a]; exact h.1 a,
      fun a => by rw [outside a]; exact h.2 a⟩

end TlsAuthentication.Witness.Site
