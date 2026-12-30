module

public import TlsAuthentication.Foundations.GenExecReduction
public import TlsAuthentication.Foundations.ShareExactSchedule
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all tls.Config
import all tls.KeySchedule

/-! # Splitting the remaining channel budget by slot and share

Exactly three suites and two groups may be charged for each slot and
share position. This leaves two comparisons per combination. Selection
of a combination is allowed to depend on the full experiment outcome.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}
open Origins (sessionCost)
open Origins.ShareCases (Mismatch)
open Origins.SessionProduct (law Draw project)
open ServiceMass (Required)
open Spec.Tlsext Spec.Tls13
open Origins.ShareExact (Success)
variable {k i j off : Nat} {x : Draw Ω} {group : NamedGroup} {s : Suite} {f δ : Rat}

variable {Ξ : Type} {joint : Law Ξ} {E : Ξ → Prop}

private theorem per_suite {F : Suite → Ξ → Prop}
    (each : ∀ s, Channel.Offered s → joint.probability (F s) ≤ ε) :
    joint.probability (fun x => ∃ s, Channel.Offered s ∧ F s x) ≤ ε + (ε + ε) := by
  have rhs := Origins.event_union joint
    (P := fun x => F aes256GcmSha384 x ∨ F chacha20Poly1305Sha256 x)
    (fun _ _ h => h) (each _ (.inr (.inl rfl))) (each _ (.inr (.inr rfl)))
  refine Origins.event_union _ ?_ (each aes128GcmSha256 (.inl rfl)) rhs
  rintro x _ ⟨s,offered,h⟩
  rcases offered with rfl | rfl | rfl
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr h)

private theorem per_group {F : NamedGroup → Suite → Ξ → Prop}
    (each : ∀ g ∈ supportedGroups, ∀ s, Channel.Offered s → joint.probability (F g s) ≤ ε) :
    joint.probability (fun x => ∃ g ∈ supportedGroups, ∃ s, Channel.Offered s ∧ F g s x) ≤
      (ε + (ε + ε)) + (ε + (ε + ε)) := by
  refine Origins.event_union _ ?_
    (per_suite (each NamedGroup.X25519MLKEM768 (by simp [supportedGroups])))
    (per_suite (each NamedGroup.x25519 (by simp [supportedGroups])))
  rintro x _ ⟨g,hg,h⟩
  simp only [supportedGroups,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · exact .inl h
  exact .inr h

public theorem six_cases (slots count : Nat)
    (F : Nat → Nat → NamedGroup → Suite → Ξ → Prop)
    (cover : ∀ x, joint.support x → E x → ∃ i, i < slots ∧ ∃ j, j < count ∧
      ∃ g ∈ supportedGroups, ∃ s, Channel.Offered s ∧ F i j g s x)
    (each : ∀ i, i < slots → ∀ j, j < count → ∀ g ∈ supportedGroups,
      ∀ s, Channel.Offered s → joint.probability (F i j g s) ≤ ε + ε) :
    joint.probability E ≤ 12 * (slots : Rat) * (count : Rat) * ε := by
  have six : (ε+ε + (ε+ε + (ε+ε))) + (ε+ε + (ε+ε + (ε+ε))) = 12*ε := by
    rw [show (12 : Rat) = (1+1 + (1+1 + (1+1))) + (1+1 + (1+1 + (1+1))) by decide +kernel]
    simp only [Rat.add_mul,Rat.one_mul]
  have bound := joint.union_bound slots
    (fun i x => ∃ j, j < count ∧ ∃ g ∈ supportedGroups, ∃ s, Channel.Offered s ∧ F i j g s x)
    ((count : Rat) * (12 * ε)) (fun i hi => by
      refine joint.union_bound _ _ _ ?_
      intro j hj
      rw [← six]
      exact per_group (each i hi j hj))
  rw [← Rat.mul_assoc (slots : Rat),← Rat.mul_assoc, Rat.mul_comm _ 12,← Rat.mul_assoc] at bound
  exact Rat.le_trans (Origins.event_le _ cover) bound

end TlsAuthentication.Foundations.Generator.Machine
