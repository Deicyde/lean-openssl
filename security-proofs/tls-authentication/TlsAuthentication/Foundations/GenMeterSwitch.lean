module

public import TlsAuthentication.Foundations.GenMeterReplay
public import TlsAuthentication.Foundations.GenMeterLater
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-! # The successful exchange and its schedule test

Keep the two one-sided errors explicit. The first is a missed selection
on the real exchange. The second is the part of the ideal exchange test
that the real schedule test fails to detect. The two games use the very
same session product, including the reserve for later tests.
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
open Origins.ShareExact (channel success_gap digest_room accepts advice extracted)
open Origins.SessionProduct (scheduleWidth schedule_width Compiler EligiblePlayer outside slice)
attribute [local irreducible] Channel.exchange


@[expose] public def perCase (d : Deployment Ω S) (e : Advantages) (δ : Rat) :=
  δ + e.schedule + (2 * (attempts d.limits : Rat)) * (e.finished + e.record)

public theorem price_nonneg (d : Deployment Ω S) (errors : e.Nonnegative)
    (pos : 0 ≤ δ) : 0 ≤ perCase d e δ := by
  obtain ⟨_,_,_,_,_,sh,fin,rec⟩ := errors
  exact Rat.add_nonneg (Rat.add_nonneg pos sh) (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.add_nonneg fin rec))

private theorem compose_cost {p x y z u v h : Rat} (first : p ≤ x + u)
    (middle : x ≤ y + δ) (second : y ≤ z + v)
    (tail : z ≤ h) : p ≤ δ + h + (u + v) := by
  have moved := Rat.le_trans first (Rat.add_le_add_right.mpr
    (Rat.le_trans middle (Rat.add_le_add_right.mpr
      (Rat.le_trans second (Rat.add_le_add_right.mpr tail)))))
  rw [Rat.add_comm (h + v) δ, ← Rat.add_assoc δ h v, Rat.add_assoc (δ+h), Rat.add_comm v u] at moved
  exact moved

@[expose] public noncomputable def lost {Ξ : Type} (joint : Law Ξ) (P Q : Ξ → Prop) :=
  joint.probability (fun x => P x ∧ ¬ Q x)

private theorem step {Ξ : Type} (joint : Law Ξ) (P Q : Ξ → Prop) :
    joint.probability P ≤ joint.probability Q + lost joint P Q :=
  joint.probability_le_add (fun _ _ miss hit =>
    Classical.byContradiction fun no => miss ⟨hit,no⟩)

public theorem selected_bound
    (coins : IndependentCoins d plan en) (width : 32 ≤ q.draws)
    (lt : i < plan.slots) (fit : off + Channel.clientWidth group ≤ q.draws)
    (offer : Channel.Offered s) (supported : group ∈ supportedGroups) (space : scheduleWidth s ≤ k)
    (choose : Origins.ShareExact.Advice d → EligiblePlayer (q.limits 0)) (expand : Compiler Ω (q.limits 16))
    (game : Channel.ExtractedKey (q.limits 0) f δ)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (tail : Later (channel coins width lt fit offer supported space choose expand)
      (attempts d.limits)) :
    let joint := law d.law q k
    let b := channel coins width lt fit offer supported space choose expand
    let yes := Success (d := d) (q := q) plan en i off s group choose
    let live := Active d plan en q a i off group s
    joint.probability live ≤ perCase d e δ +
      (lost joint live (yes false) + lost joint (yes true) (b.expanded false)) := by
  dsimp only
  unfold perCase
  rw [Rat.add_assoc δ e.schedule]
  exact compose_cost (step _ _ _)
    (success_gap coins width lt fit (digest_room space) choose offer supported game).1
    (step _ _ _) (tail.bound (e := e) schedule finished record)

end TlsAuthentication.Foundations.Generator.Machine
