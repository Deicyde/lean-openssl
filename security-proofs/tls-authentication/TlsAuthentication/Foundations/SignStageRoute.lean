module

public import TlsAuthentication.Foundations.SignStageNetwork
public import TlsAuthentication.Foundations.SignStageHistory
public import TlsAuthentication.Foundations.SignStageSplit
public import TlsAuthentication.Foundations.SignGatesColumns
public import TlsAuthentication.Foundations.CaFeedPacket
public import TlsAuthentication.Foundations.CaGateCharge
import all TlsAuthentication.Foundations.CaFeedPacket
import all TlsAuthentication.Foundations.ExtractWire
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Control and disclosure wires for a replayed network round -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (stack roundCode)
open Authority.Exact (atGate)
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

variable {r : Round} {src : A → Bits} {past : A → Option Bits} {first extra : Code}

@[expose] public def FrameWires (src : A → Bits) (past : A → Option Bits) (r : Round) : Prop :=
  (∃ j, ∀ u, wire (src u) j = (past u).isSome) ∧
  (∃ pins : Vector Nat 3, ∀ u, (past u).isSome = true →
    readNat (src u) pins.toList = Source.control r ((past u).getD [])) ∧
  (∀ k, ∃ j, ∀ u, (past u).isSome = true →
    wire (src u) j = (Source.index r ((past u).getD [])).testBit k)

public theorem found_past {p : Option Bits} (ok : p.isSome = true) : p = some (p.getD []) := by
  cases p <;> simp_all

private theorem bit_of_number (r : Round) (k : Nat) :
    ∃ j, ∀ xs, wire (gates xs r.code) j = (Source.index r xs).testBit k := by
  by_cases h : k < r.argument.length
  · exact ⟨r.argument[k],fun xs => Authority.Machine.read_bit _ _ _ h⟩
  refine ⟨r.code.length,fun xs => ?_⟩
  have e : wire (gates xs r.code) r.code.length = false :=
    wire_after (false :: true :: xs) r.code 0
  rw [e]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Authority.Extract.Replay.read_bound (gates xs r.code) r.argument)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))).symm

public theorem frame_first (env : Conditional.Environment d plan en q)
    (round : a.val[0]? = some r) :
    FrameWires (fun u => gates (live 0 (row u)) r.code) (presentAt 0 ∘ row) r := by
  refine ⟨⟨r.code.length+1,?_⟩,⟨r.tag,?_⟩,?_⟩
  · intro u
    rw [Function.comp_apply,stage_start env _ round]
    exact wire_after (false :: true :: live 0 (row u)) r.code 1
  · intro u _
    rw [Function.comp_apply,stage_start env _ round]
    rfl
  intro k
  obtain ⟨j,h⟩ := bit_of_number r k
  refine ⟨j,fun u _ => ?_⟩
  rw [Function.comp_apply,stage_start env _ round]
  exact h _

public theorem frame_stack {pins : List Nat}
    (yes : ∃ j, ∀ u, wire (gates (src u) first) j = (past u).isSome)
    (hit : ∀ u bs, past u = some bs → ∀ j ∈ accesses r,
      wire (pins.map (wire (gates (src u) first))) j = wire bs j) :
    FrameWires (fun u => gates (src u) (stack first (roundCode r) pins).gates) past r := by
  let shift := atGate (pins.map (·+2)) (roundCode r).gates.length
  have agree := fun u (hu : (past u).isSome = true) =>
    round_values (hit u _ (found_past hu))
  obtain ⟨j,h⟩ := yes
  refine ⟨⟨(roundCode r).gates.length+2+j,fun u =>
    (Authority.Machine.stack_preserve _ _ _ _ _).trans (h u)⟩,⟨r.tag.map shift,?_⟩,?_⟩
  · intro u hu
    rw [Vector.toList_map,Authority.Machine.stack_read]
    exact (agree u hu).1
  intro k
  obtain ⟨i,bit⟩ := bit_of_number r k
  refine ⟨shift i,fun u hu => ?_⟩
  rw [← (agree u hu).2.1,Authority.Machine.stack_wire]
  exact bit _

public theorem frame_suffix (h : FrameWires (fun u => gates (src u) first) past r)
    (extra : Code) :
    FrameWires (fun u => gates (src u) (first ++ extra)) past r := by
  have keep (u : A) (j : Nat) :
      wire (gates (src u) (first ++ extra)) (extra.length+j) = wire (gates (src u) first) j := by
    exact (congrArg (fun ys => wire ys (extra.length+j))
      (run_append (false :: true :: src u) first extra)).trans (wire_after _ _ _)
  obtain ⟨⟨j,on⟩,⟨pins,tag⟩,arg⟩ := h
  refine ⟨⟨extra.length+j,fun u => (keep u _).trans (on u)⟩,⟨pins.map (extra.length+·),?_⟩,?_⟩
  · intro u hu
    rw [Vector.toList_map,Authority.Exact.read_eq _ _ _ (keep u),tag u hu]
  intro k
  obtain ⟨j,hj⟩ := arg k
  exact ⟨extra.length+j,fun u hu => (keep u _).trans (hj u hu)⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
