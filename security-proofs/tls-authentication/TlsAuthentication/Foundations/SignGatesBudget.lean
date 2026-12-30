module

public import TlsAuthentication.Foundations.SignGatesTaps
public import TlsAuthentication.Foundations.SignGatesSchedule
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # A fixed ordering for every instruction in the calibrated signing program -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

open Authority.Machine (Fragment assembleCalls callCount extraCost)

@[expose] public def componentsUsed (steps : List Fragment) : List Cost.Code :=
  steps.filterMap fun
    | .call c _ => some c
    | .gates _ => none

public theorem used_count (steps : List Fragment) :
    (componentsUsed steps).length = callCount steps := by
  induction steps with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp only [componentsUsed,List.filterMap_cons,List.length_cons,
      callCount,List.map_cons,List.sum_cons,Fragment.calls] at ih ⊢ <;> omega

private theorem small_code (ok : codes.Fits (2^40)) {c : Cost.Code} {k : Nat}
    (mem : c ∈ roster codes k) : c.size ≤ 2^40 := by
  obtain ⟨group,copy,member⟩ := List.mem_flatten.mp mem
  rw [(List.mem_replicate.mp copy).2] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ok.1
  · exact ok.2.2.1
  exact ok.2.1

@[expose] public def Scheduled (codes : Components) (k : Nat)
    (src : A → Bits) (cols : List (Bit A)) : Prop :=
  ∃ steps, (componentsUsed steps).Sublist (roster codes k) ∧
    (∀ c pins, Fragment.call c pins ∈ steps → ∀ i ∈ pins, i ≤ 64*2^40) ∧
    extraCost steps ≤ 100*2^40 ∧
    ∀ f ∈ cols, ReadsLocal steps src f.value 29 f.check

public theorem Scheduled.wired {k : Nat} {src : A → Bits} {cols : List (Bit A)}
    (ready : Scheduled codes k src cols) (ok : codes.Fits (2^40)) (low : k ≤ 64) :
    WiredFields src cols := by
  obtain ⟨steps,order,addresses,extra,read⟩ := ready
  refine ⟨steps,?_,?_,extra,fun f hf => (read f hf).reads⟩
  · rintro (_ | ⟨c,pins⟩) mem
    · trivial
    refine ⟨small_code ok (order.subset ?_),addresses c pins mem⟩
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  have count := order.length_le
  rw [used_count,roster_length] at count
  omega

/-- The lengths here are chosen independently of the paths taken on each sample. -/
@[expose] public def ScheduledPlayer (codes : Components) (row : A → Supported d plan q a z) :=
  (∀ i, i < a.val.length → Relevant row i →
    Scheduled codes (i+1) (live i ∘ row) (controls q (queriesWith codes row i))) ∧
  Scheduled codes a.val.length (live a.val.length ∘ row) (controls q (answersWith codes row)) ∧
  Scheduled codes a.val.length (live a.val.length ∘ row) (right 2048 (answersWith codes row))

public theorem ScheduledPlayer.wiring (ready : ScheduledPlayer codes row)
    (ok : codes.Fits (2^40)) (network : d.limits = Calibration.network) :
    Wiring codes row := by
  have le := a.property.1
  have len : a.val.length ≤ 64 := Nat.le_trans le (Nat.le_of_eq (congrArg Limits.rounds network))
  exact ⟨fun i hi active => (ready.1 i hi active).wired ok (Nat.le_trans hi len),
    ready.2.1.wired ok len,ready.2.2.wired ok len⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
