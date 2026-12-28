module

public import TlsAuthentication.Foundations.SessionProductSlice
public import TlsAuthentication.Foundations.SessionGeneralExchange
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Witness.Uniform
import TlsAuthentication.Witness.Dispersion
import all TlsAuthentication.Witness.ClientCalls

/-!
# Exchange coins on a fixed ideal share and service slot

The client bytes come from a fixed interval of the generator product.
The service bytes start after the ServerHello random in the original
slot, whose other coins and enrollment seed stay in the experiment.
-/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Composition Witness Spec.TlsConn Spec.Tlsext Channel SessionProduct

variable {Ω Ξ S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {base : Law Ω} {law : Law Ξ} {project : Ξ → Ω} {tape : Ξ → Bytes} {size : Nat}

private theorem constant (u : Oracle.Uniform law tape size) :
    Split law (fun _ => ()) tape size := by
  refine ⟨u, ?_⟩
  rintro ⟨⟩ b
  simp only [true_and, law.probability_true, Rat.one_mul]

/-- The actual service tape contains a uniform exchange block for each slot. -/
public theorem slot_uniform (coins : IndependentCoins d plan en)
    {i : Nat} (lt : i < plan.slots) (group : NamedGroup) :
    Oracle.Uniform d.law (fun ω =>
      ((d.server.ephemeral (d.initial ω) i).drop 32).take (serverWidth group))
      (serverWidth group) := by
  have bound : serverWidth group ≤ 64 := by unfold serverWidth; split <;> decide
  have mul := Nat.mul_le_mul_right (96 + en.signWidth) lt
  rw [Nat.succ_mul] at mul
  refine uniform_congr (((constant coins.joint).interval
    (en.width + i * (96 + en.signWidth) + 32) (serverWidth group) (by omega)).uniform) ?_
  intro ω hw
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
  rw [← List.drop_drop,joined,← List.append_assoc,← List.append_assoc,List.append_assoc
    (en.seed ω ++ pre),List.drop_left' headLen]
  unfold part
  rw [List.append_assoc,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop,len]; omega)]

private theorem generator_split (joint : Generator.Product base law project tape size) :
    Split law project tape size := by
  refine ⟨joint.1, ?_⟩
  intro a b
  by_cases len : b.length = size
  · have pos := Rat.pow_pos (n := size) (by decide : (0:Rat) < 256)
    have nz := (Rat.lt_iff_le_and_ne.mp pos).2.symm
    have eq : law.probability (fun x => project x = a ∧ tape x = b) * (256:Rat)^size =
        (law.probability (fun x => project x = a) * law.probability (fun x => tape x = b)) *
          (256:Rat)^size := by
      rw [Rat.mul_assoc, joint.1.2 b len, Rat.mul_one, joint.2.1 (fun x => x = a)]
      exact joint.2.2 (fun x => x = a) b len
    have h := congrArg (fun r => r / (256:Rat)^size) eq
    rwa [Rat.mul_div_cancel nz, Rat.mul_div_cancel nz] at h
  · have no : ∀ x, law.support x → tape x ≠ b := fun x hx eq =>
      len ((congrArg List.length eq.symm).trans (joint.1.1 x hx))
    rw [law.probability_congr (P := fun x => project x = a ∧ tape x = b)
      (Q := fun _ => False) (fun x hx => iff_false_intro (fun e => no x hx e.2)),
      law.probability_congr (P := fun x => tape x = b) (Q := fun _ => False)
        (fun x hx => iff_false_intro (no x hx)), law.probability_false, Rat.mul_zero]

private theorem marginal_support (joint : Generator.Product base law project tape size)
    (x : Ξ) (hx : law.support x) : base.support (project x) := by
  apply Classical.byContradiction
  intro missing
  have pos := Site.Handshake.positive law (fun y => project y = project x) x hx rfl
  rw [joint.2.1 (fun z => z = project x),
    base.probability_congr (Q := fun _ => False) (by
      intro y hy
      exact iff_false_intro (fun h => missing (h ▸ hy))),
    base.probability_false] at pos
  exact Rat.lt_irrefl pos

/-- The full game input is uniform even when the slot belongs to the
original deployment. Independence is used before any adaptive selection. -/
public theorem input_uniform (joint : Generator.Product d.law law project tape size)
    (coins : IndependentCoins d plan en)
    {i : Nat} (lt : i < plan.slots) (group : NamedGroup)
    {off : Nat} (fit : off + clientWidth group ≤ size) :
    Oracle.Uniform law (fun x => ((tape x).drop off).take (clientWidth group) ++
      ((d.server.ephemeral (d.initial (project x)) i).drop 32).take (serverWidth group))
      (clientWidth group + serverWidth group) := by
  let k := clientWidth group
  let m := serverWidth group
  let f := fun ω => ((d.server.ephemeral (d.initial ω) i).drop 32).take m
  let left := fun x => ((tape x).drop off).take k
  let aux := fun x => ((project x,(tape x).take off), ((tape x).drop off).drop k)
  have h : Split law aux left k := (generator_split joint).interval off k fit
  have s : Oracle.Uniform d.law f m := slot_uniform coins lt group
  change Oracle.Uniform law (fun x => left x ++ f (project x)) (k + m)
  constructor
  · intro x hx
    rw [List.length_append, h.uniform.1 _ hx, s.1 _ (marginal_support joint x hx)]
  intro bs len
  have indep := law.independent_event left aux (law.swap_joint aux left h.joint)
    (bs.take k) (fun x => f (project x) = bs.drop k) (by
      intro x y _ _ eq
      have e : project x = project y := congrArg (fun z => z.1.1) eq
      rw [e])
  have split := law.probability_congr (P := fun x => left x ++ f (project x) = bs)
    (Q := fun x => left x = bs.take k ∧ f (project x) = bs.drop k) (by
      intro x hx
      have plen := h.uniform.1 _ hx
      constructor
      · intro eq
        rw [← eq, ← plen, List.take_left, List.drop_left]
        exact ⟨rfl, rfl⟩
      · rintro ⟨a,b⟩
        rw [a, b, List.take_append_drop])
  rw [split, indep, joint.2.1 (fun ω => f ω = bs.drop k), pow_append,
    ← Rat.mul_assoc, Rat.mul_assoc _ _ ((256:Rat)^m),
    s.2 _ (by rw [List.length_drop, len]; omega), Rat.mul_one]
  exact h.uniform.2 _ (by rw [List.length_take, len]; omega)

end TlsAuthentication.Foundations.Origins.ShareCases
