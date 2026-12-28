module

public import TlsAuthentication.Foundations.ShareExactPair
public import TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Foundations.IndepCoins
import all TlsAuthentication.Foundations.Channel

/-!
# The exchange interval on the original service sampler

Keep the full bounded host grid and everything in the joint enrollment
and service tape except the exchange bytes of the selected service slot.
The public random at the beginning of the slot is retained.
-/
namespace TlsAuthentication.Foundations.Origins.ShareExact
open Targets Composition Witness Spec.TlsConn Spec.Tlsext Channel SessionProduct

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

/-- The original service distribution and the host grid are independent. -/
public theorem deployment_split (coins : IndependentCoins d plan en) :
    Split d.law (hostGrid d) (fun ω => en.seed ω ++ serviceTape d plan ω)
      (en.width + plan.slots * (96 + en.signWidth)) := by
  refine ⟨coins.joint, d.law.swap_joint _ _ ?_⟩
  intro bs g
  let k := (d.limits.rounds + 1) * d.limits.bytesPerPart
  have nz := (Rat.lt_iff_le_and_ne.mp (Rat.pow_pos (n := k) (by decide : (0:Rat) < 256))).2.symm
  have cell := IndependentCoins.host_cell coins (fun a b => a ++ b = bs) g
  have grid := IndependentCoins.host_cell coins (fun _ _ => True) g
  simp only [true_and, d.law.probability_true] at grid
  have eq : d.law.probability (fun ω => en.seed ω ++ serviceTape d plan ω = bs ∧ hostGrid d ω = g)
      * (256:Rat)^k = (d.law.probability (fun ω => en.seed ω ++ serviceTape d plan ω = bs) *
      d.law.probability (fun ω => hostGrid d ω = g)) * (256:Rat)^k := by
    unfold k
    rw [cell,Rat.mul_assoc,grid,Rat.mul_one]
  have cut := congrArg (· / (256:Rat)^k) eq
  rwa [Rat.mul_div_cancel nz, Rat.mul_div_cancel nz] at cut

public abbrev ServiceOutside (d : Deployment Ω S) :=
  ((Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8) × Bytes) × Bytes

@[expose] public def slotStart (en : Enrollment Ω) (i : Nat) :=
  en.width + i * (96 + en.signWidth) + 32

@[expose] public def serviceOutside (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (i : Nat) (group : NamedGroup) (ω : Ω) : ServiceOutside d :=
  let tape := en.seed ω ++ serviceTape d plan ω
  ((hostGrid d ω, tape.take (slotStart en i)), (tape.drop (slotStart en i)).drop (serverWidth group))

@[expose] public def serverCoins (d : Deployment Ω S) (i : Nat) (group : NamedGroup) (ω : Ω) :=
  ((d.server.ephemeral (d.initial ω) i).drop 32).take (serverWidth group)

public theorem slot_exact (coins : IndependentCoins d plan en)
    {i : Nat} (lt : i < plan.slots) (group : NamedGroup) (ω : Ω) (hw : d.law.support ω) :
    ((en.seed ω ++ serviceTape d plan ω).drop (slotStart en i)).take (serverWidth group) =
      serverCoins d i group ω := by
  have bound : serverWidth group ≤ 64 := by unfold serverWidth; split <;> decide
  let part := fun j => d.server.ephemeral (d.initial ω) j ++ plan.signCoins (d.initial ω) j
  let pre := (List.range i).flatMap part
  have width : pre.length = i * (96 + en.signWidth) := by
    have same : ((List.range i).map fun j => (part j).length) =
        (List.range i).map (fun _ => 96 + en.signWidth) := by
      apply List.map_congr_left
      intro j mem
      obtain ⟨ephemeral,sign⟩ := coins.lengths ω hw j (Nat.lt_trans (List.mem_range.mp mem) lt)
      rw [show part j = _ from rfl,List.length_append,ephemeral,sign]
    unfold pre
    rw [List.length_flatMap,same,List.map_const',List.sum_replicate_nat,List.length_range]
  have headLen : (en.seed ω ++ pre).length = en.width + i * (96 + en.signWidth) := by
    rw [List.length_append,coins.seedLength ω hw,width]
  have split : ∃ suffix, serviceTape d plan ω = pre ++ part i ++ suffix := by
    unfold serviceTape
    rw [show plan.slots = i.succ + (plan.slots-i.succ) by omega,List.range_add,
      List.flatMap_append,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,rfl⟩
  obtain ⟨suffix,joined⟩ := split
  have len := (coins.lengths ω hw i lt).1
  rw [slotStart,← List.drop_drop,joined,← List.append_assoc,← List.append_assoc,List.append_assoc
    (en.seed ω ++ pre),List.drop_left' headLen]
  unfold part serverCoins
  rw [List.append_assoc,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop,len]; omega)]

public theorem server_split (coins : IndependentCoins d plan en)
    {i : Nat} (lt : i < plan.slots) (group : NamedGroup) :
    Split d.law (serviceOutside d plan en i group) (serverCoins d i group) (serverWidth group) := by
  have bound : serverWidth group ≤ 64 := by unfold serverWidth; split <;> decide
  have mul := Nat.mul_le_mul_right (96 + en.signWidth) lt
  rw [Nat.succ_mul] at mul
  exact change_tape ((deployment_split coins).interval (slotStart en i) (serverWidth group)
    (by unfold slotStart; omega)) (slot_exact coins lt group)

public theorem recover_service (coins : IndependentCoins d plan en)
    {i : Nat} (lt : i < plan.slots) (group : NamedGroup) (ω : Ω) (hw : d.law.support ω) :
    let aux := serviceOutside d plan en i group ω
    aux.1.2 ++ serverCoins d i group ω ++ aux.2 = en.seed ω ++ serviceTape d plan ω := by
  dsimp only [serviceOutside]
  rw [← slot_exact coins lt group ω hw, List.append_assoc, List.take_append_drop, List.take_append_drop]

end TlsAuthentication.Foundations.Origins.ShareExact
