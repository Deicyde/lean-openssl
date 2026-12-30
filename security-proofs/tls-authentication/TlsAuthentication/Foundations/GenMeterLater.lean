module

public import TlsAuthentication.Foundations.ShareCasesChannels
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel

/-!
# Loss after the key exchange

The ideal expansion event is covered by two directions of terminal
tests. Charge the expansion comparison once, then sum the Finished
and record bounds over those tests. No exchange premise enters here.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Origins Channel

@[expose] public def Later {Ξ : Type} {joint : Law Ξ} {q : Resources}
    (b : Origins.Branch joint q) (tests : Nat) : Prop :=
  ∃ T : Nat → Ξ → Prop,
    (∀ x, joint.support x → b.expanded true x → ∃ j, j < 2 * tests ∧ T j x) ∧
    ∀ j, j < 2 * tests → ∃ terminal : Origins.Terminal joint q, terminal.Covers (T j)

variable {Ξ : Type} {joint : Law Ξ} {q : Resources} {e : Advantages}
  {b : Origins.Branch joint q} {tests : Nat}

public theorem Later.bound (h : Later b tests)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    joint.probability (b.expanded false) ≤
      e.schedule + (2 * (tests : Rat)) * (e.finished + e.record) := by
  obtain ⟨T,cover,cases⟩ := h
  have terminals (j : Nat) (hj : j < 2 * tests) :
      joint.probability (T j) ≤ e.finished + e.record := by
    obtain ⟨terminal,valid⟩ := cases j hj
    exact terminal.bound (e := e) valid finished record
  have cost := Rat.le_trans (event_le joint cover)
    (joint.union_bound (2 * tests) T _ terminals)
  rw [Rat.natCast_mul,show ((2 : Nat) : Rat) = 2 from rfl] at cost
  have gap := b.expand.gap (fun p => expandGuess b.suite p false)
    (fun p => expandGuess b.suite p true)
    (schedule.2 b.suite b.offered joint _ b.expand.uniform)
  rw [Rat.add_comm]
  exact Rat.le_trans gap.1 (Rat.add_le_add_right.mpr cost)

end TlsAuthentication.Foundations.Generator.Machine
