module

public import TlsAuthentication.Foundations.SignLocateLeaf
public import TlsAuthentication.Foundations.SignLocateAlign
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # Reading the exact leaf bytes and their length with fixed wires -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

open Authority.Packet.Fragments (fee)
open Observed (Measured MeasuredHead columns restrict Resolves publicAt Priced Asked Answered)

private theorem leaf_byte (u : Supported d plan q a z) {j : Nat} (hj : j < (leaf u).length) :
    7+j < (certData u).length ∧ (certData u)[7+j]? = (leaf u)[j]? := by
  obtain ⟨tail,eq⟩ := leaf_bytes u
  unfold certData
  rw [eq,List.append_assoc]
  constructor
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  rw [List.getElem?_append_right (Nat.le_add_right 7 j)]
  simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel_left,List.getElem?_append_left hj]

public theorem leaf_header (u : Supported d plan q a z) (j : Fin 24) :
    3 + position j.val < (certData u).length ∧
    ((certData u)[3 + position j.val]?.getD 0).toNat.testBit (j.val%8) =
      (leaf u).length.testBit j.val := by
  obtain ⟨tail,eq⟩ := leaf_bytes u
  unfold certData
  rw [eq,List.append_assoc]
  constructor
  · simp only [List.length_append,List.length_cons,List.length_nil]
    have h : position j.val ≤ 3 := by unfold position; split; decide; split <;> decide
    omega
  unfold position
  split
  · change (UInt8.ofNat ((leaf u).length)).toNat.testBit (j.val%8) = _
    rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      Nat.mod_eq_of_lt (by omega)]
  split
  · change (UInt8.ofNat ((leaf u).length / 2^8)).toNat.testBit (j.val%8) = _
    rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      Nat.testBit_div_two_pow,show j.val%8+8=j.val by omega]
  change (UInt8.ofNat ((leaf u).length / 2^16)).toNat.testBit (j.val%8) = _
  rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
    Nat.testBit_div_two_pow,show j.val%8+16=j.val by omega]

@[expose] public def LeafView (row : A → Supported d plan q a z) (src : A → Bits) :=
  Available src 24 (fun u => (leaf (row u)).length) ∧ Window (leaf ∘ row) src (fun _ => 0)

public theorem CertificateView.leaf_wires (view : CertificateView row src) :
    LeafView row src := by
  constructor
  · intro j
    obtain ⟨i,h⟩ := view.2 (3+position j.val) ⟨j.val%8,by omega⟩
    simp only [Nat.zero_add,Function.comp_apply] at h
    exact ⟨i,fun u => (h u (leaf_header (row u) j).1).trans
      (leaf_header (row u) j).2⟩
  intro j b
  obtain ⟨i,h⟩ := view.2 (7+j) b
  refine ⟨i,fun u hj => ?_⟩
  rw [Nat.zero_add] at hj
  obtain ⟨valid,eq⟩ := leaf_byte (row u) hj
  rw [h u (by rw [Nat.zero_add]; exact valid)]
  simp only [Function.comp_apply,eq,Nat.zero_add]

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
