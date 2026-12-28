module

public import TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.SessionUnion
import all tls.Config
import all tls.KeySchedule
import TlsAuthentication.Witness.Uniform

/-!
# Charging exchange failure before the slot and share are selected

Use the failure component of the original extracted-key game. Each
candidate starts at a fixed offset, which may depend on group and share
number. The slot, share and group eventually chosen may depend on the
entire sample. No independence of these choices is required.
-/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Composition Witness Spec.TlsConn Spec.Tlsext Channel

attribute [local irreducible] exchange Witness.bytes

variable {Ω Ξ S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {law : Law Ξ} {project : Ξ → Ω} {tape : Ξ → Bytes} {size : Nat}
  {l : Limits} {fail dist : Rat}

/-- The game's additional ideal digest can be integrated out exactly
because the failure bit uses only the exchange input. -/
public theorem game_failure (game : ExtractedKey l fail dist)
    {group : NamedGroup} (hg : group ∈ supportedGroups)
    {input : Ξ → Bytes} (u : Oracle.Uniform law input (clientWidth group + serverWidth group)) :
    law.probability (fun x => exchange group (input x) = none) ≤ fail := by
  let s := Spec.Tls13.aes128GcmSha256
  have step := (game s (.inl rfl) group hg _ _ (extend_uniform u s.hash.L)).1
  rw [← (Witness.product law s.hash.L).2.1 (fun x => exchange group (input x) = none)]
  refine Rat.le_trans (event_le _ ?_) step
  intro x hx h
  have len := u.1 x.1 ((extend_support _ _ _).mp hx).1
  rw [List.take_left' len]
  exact h

@[expose] public def Fails (d : Deployment Ω S) (project : Ξ → Ω) (tape : Ξ → Bytes)
    (size i off : Nat) (group : NamedGroup) (x : Ξ) : Prop :=
  off + clientWidth group ≤ size ∧
    exchange group (((tape x).drop off).take (clientWidth group) ++
      ((d.server.ephemeral (d.initial (project x)) i).drop 32).take (serverWidth group)) = none

/-- Out-of-range windows contribute no failure probability. -/
public theorem fixed_bound (joint : Generator.Product d.law law project tape size)
    (coins : IndependentCoins d plan en) (game : ExtractedKey l fail dist) (nn : 0 ≤ fail)
    {i : Nat} (lt : i < plan.slots) (off : Nat)
    (group : NamedGroup) (hg : group ∈ supportedGroups) :
    law.probability (Fails d project tape size i off group) ≤ fail := by
  by_cases fit : off + clientWidth group ≤ size
  · refine Rat.le_trans (event_le law ?_) (game_failure game hg (input_uniform joint coins lt group fit))
    exact fun _ _ h => h.2
  · rw [law.probability_congr (Q := fun _ => False)
      (fun _ _ => iff_false_intro (fun h => fit h.1)),law.probability_false]
    exact nn

@[expose] public def AnyFailure (d : Deployment Ω S) (plan : ServicePlan S)
    (project : Ξ → Ω) (tape : Ξ → Bytes) (size count : Nat)
    (offset : Nat → NamedGroup → Nat) (x : Ξ) : Prop :=
  ∃ i, i < plan.slots ∧ ∃ j, j < count ∧ ∃ g ∈ supportedGroups,
    Fails d project tape size i (offset j g) g x

public theorem any_bound (joint : Generator.Product d.law law project tape size)
    (coins : IndependentCoins d plan en) (game : ExtractedKey l fail dist) (nn : 0 ≤ fail)
    (count : Nat) (offset : Nat → NamedGroup → Nat) :
    law.probability (AnyFailure d plan project tape size count offset) ≤
      (plan.slots : Rat) * ((count : Rat) * (fail + fail)) := by
  unfold AnyFailure
  refine law.union_bound _ _ _ (fun i hi => law.union_bound _ _ _ (fun j _ => ?_))
  refine event_union law ?_
    (fixed_bound joint coins game nn hi (offset j NamedGroup.X25519MLKEM768) NamedGroup.X25519MLKEM768 (by simp [supportedGroups]))
    (fixed_bound joint coins game nn hi (offset j NamedGroup.x25519) NamedGroup.x25519 (by simp [supportedGroups]))
  rintro x _ ⟨g, hg, h⟩
  simp only [supportedGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact .inl h
  · exact .inr h

end TlsAuthentication.Foundations.Origins.ShareCases
