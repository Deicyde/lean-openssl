module

public import TlsAuthentication.Foundations.Randomness
public import TlsAuthentication.Foundations.Traffic

/-!
# Host independence and the adaptive population

The deployment interpreter accepts exactly the eligible circuits. Program
length bounds all continuations and the charged packet capacity bounds all
input traffic, before inspecting any execution. Public inputs are a function
of enrollment on support, so independence of the host grid from enrollment
and private state implies the host law used in the authentication target.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

/-- Independence is preserved by the public projection of the enrollment
sampler. No conditioning on acceptance or on the program is involved. -/
public theorem host_law (registry : Registered d en) (coins : IndependentCoins d plan en) :
    d.game.HostLaw := by
  intro (tape : Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8) event
  let pull := fun seed state => event (en.generate seed).1 state
  have changeEvent (ω : Ω) (hw : d.law.support ω) :
      pull (en.seed ω) (d.initial ω) ↔ event (d.publicInput ω) (d.initial ω) := by
    unfold pull
    rw [registry.sampled ω hw]
  have lhs := d.law.probability_congr
    (P := fun ω => pull (en.seed ω) (d.initial ω) ∧
      ∀ i j, d.host ω i.val .randomByte j.val = tape i j)
    (Q := fun ω => event (d.publicInput ω) (d.initial ω) ∧
      ∀ i j, d.host ω i.val .randomByte j.val = tape i j)
    (fun ω hw => and_congr_left fun _ => changeEvent ω hw)
  have rhs := d.law.probability_congr (fun ω hw => changeEvent ω hw)
  have result := coins.host tape pull
  rw [lhs, rhs] at result
  exact result

/-- A single program, chosen before the draw, works on all supported tapes in
both directions of the representation relation. -/
public theorem adversary_class (d : Deployment Ω S) : d.game.AdversaryClass := by
  constructor
  · exact fun c hc => ⟨⟨c, hc⟩, fun _ _ => rfl⟩
  · exact fun a => ⟨a.val, a.property, fun _ _ => rfl⟩

/-- Each command consumes one list cell, and the remaining program is shared
by all replies, even replies outside the actual endpoint's range. -/
public theorem run_within (pub : PublicInput) (p : Circuit.Program) (past : Circuit.Bits)
    {n : Nat} (hlen : p.length ≤ n) : Within n (Circuit.run pub p past) := by
  induction p generalizing past n with
  | nil => simp [Circuit.run, Within]
  | cons q qs ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      have tail : qs.length ≤ n := Nat.le_of_succ_le_succ hlen
      rw [Circuit.run]
      dsimp only
      split
      · exact fun _ => ih _ tail
      · exact fun _ => ih _ tail
      · exact fun _ => ih _ tail
      · exact fun _ => ih _ tail
      · exact fun _ => ih _ tail
      · split
        · exact fun _ => ih _ tail
        · exact True.intro
      · exact True.intro

/-- The round limit applies to all eligible adaptive programs. -/
public theorem bounded (d : Deployment Ω S) : d.game.Bounded := by
  intro a ω _
  exact run_within (d.publicInput ω) a.val _ a.property.1

/-- Deployment specialization of the packet bound on the exact observed
feed stream, for any completed client run. -/
public theorem observed_feed_capacity (d : Deployment Ω S) (a : d.Attacker) (ω : Ω)
    {i : Implementation} {view : Observation}
    (done : Composition.execute i (d.game.sample a ω).input = .done view) :
    (view.log.flatMap fun pair => feedBytes pair.1).length ≤ d.limits.work / 24 :=
  feed_capacity a.property (d.publicInput ω) d.server (d.initial ω) (execute_iff.mp done).1

end TlsAuthentication.Foundations
