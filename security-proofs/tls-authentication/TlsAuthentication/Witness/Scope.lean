module

public import TlsAuthentication.Witness.Bounds
import all Implementation
import all Spec
import all Partial
import all HostComp

/-!
# Implementation coverage is independent of the primitive games

A fixed-list correctness certificate and an estimate of how often its
assumptions hold are separate facts. The negative example keeps exactly
the same implementation field. Its domain is deliberately narrower.
It is never used as the implementation in the positive construction.
-/
namespace TlsAuthentication.Witness
open Composition Targets Foundations Conditional Spec.TlsConn

namespace Scope
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {addr : Vector UInt8 4}

/-- Restrict a given proof to lists containing no connect call. This is
perfectly valid under the upstream interface, and changes no executable. -/
@[expose] public def beforeConnect (v : VerifiedImplementation addr) :
    VerifiedImplementation addr where
  impl := v.impl
  assumptions := fun cfg host calls results events =>
    v.assumptions cfg host calls results events ∧ Call.connect ∉ calls
  correct := fun _ _ _ _ _ h run => v.correct _ _ _ _ _ h.1 run

public theorem includes_no_connect (v : VerifiedImplementation addr)
    (cfg : Config) (host : Spec.Host) (results : List Result) (events : List Event) :
    (beforeConnect v).assumptions cfg host [] results events ↔
      v.assumptions cfg host [] results events :=
  ⟨And.left, fun h => ⟨h, List.not_mem_nil⟩⟩

/-- Even if an implementation is identical, an actual existence witness
needs a proof domain that covers at least one successful trace. -/
public theorem excludes_witness (v : VerifiedImplementation d.address) :
    ¬ Realizable d plan en (beforeConnect v) := by
  rintro ⟨_, _, _, inst⟩
  obtain ⟨_, view, _, done, _, ⟨other, same, _, absent⟩, yes, _⟩ := inst.connect
  have h : other = view := Spec.Partial.done.inj (same.symm.trans done)
  subst other
  exact absent (List.mem_map.mpr ⟨_, yes, rfl⟩)

/-- Given the games, a counterexample to *universal* sufficiency for all
correctness certificates, even with the same deployment and implementation.
This does not exclude a broader certificate for that implementation. -/
public theorem same_implementation (v : VerifiedImplementation d.address)
    (games : Primitives d plan en q e) :
    ∃ w : VerifiedImplementation d.address, w.impl = v.impl ∧
      Primitives d plan en q e ∧ ¬ Realizable d plan en w :=
  ⟨beforeConnect v, rfl, games, excludes_witness v⟩

/-- A domain assumption over completed reference runs, without any claim
about their frequency or their results. -/
@[expose] public def Domain (d : Deployment Ω S) (v : VerifiedImplementation d.address) : Prop :=
  ∀ a ω, d.law.support ω → ∀ view,
    execute (spec d.address) (d.game.sample a ω).input = .done view →
    let x := (d.game.sample a ω).input
    v.assumptions x.config x.host (view.log.map Prod.fst) (view.log.map Prod.snd) view.events

@[expose] public def Diverges (d : Deployment Ω S) (a : d.Attacker) (ω : Ω) : Prop :=
  execute (spec d.address) (d.game.sample a ω).input = .loops

/-- With the genuine implementation assumptions on every completed run,
the entire residual coverage risk is exactly reference divergence. -/
public theorem coverage_eq {v : VerifiedImplementation d.address} (domain : Domain d v)
    (a : d.Attacker) :
    d.law.probability (fun ω => ¬ Covered v (d.game.sample a ω).input) =
      d.law.probability (Diverges d a) := by
  apply d.law.probability_congr
  intro ω hw
  unfold Diverges Covered
  cases done : execute (spec d.address) (d.game.sample a ω).input with
  | loops => simp
  | done view =>
    have h := domain a ω hw view done
    exact iff_of_false (fun bad => bad ⟨view, rfl, h⟩) (by intro eq; cases eq)

/-- No primitive assumption is used in the following coverage proof. -/
public theorem coverage_zero {v : VerifiedImplementation d.address} (domain : Domain d v)
    (total : ∀ a ω, d.law.support ω → ∃ view,
      execute (spec d.address) (d.game.sample a ω).input = .done view) :
    uncovered d v = 0 := by
  refine Rat.le_antisymm (worst_le d _ Rat.le_refl ?_) (worst_nonneg d _)
  intro a
  rw [coverage_eq domain a]
  have eq := d.law.probability_congr (P := Diverges d a) (Q := fun _ => False) (by
    intro ω hw
    obtain ⟨view, done⟩ := total a ω hw
    unfold Diverges
    rw [done]
    simp)
  rw [eq, d.law.probability_false]
  exact Rat.le_refl

end Scope
end TlsAuthentication.Witness
