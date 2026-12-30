module

public import TlsAuthentication.Foundations.SignStageNetwork
public import TlsAuthentication.Foundations.CaGateTail
public import TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.SignWireCost
import all TlsAuthentication.Foundations.LookupGates
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Targets.Adversary

/-!
# Pinning the external reads of one network round

Only the accessed positions need to be reconstructed. The list used to
relocate operands may have gaps, but each gap points to wire zero and
requires no gates. Decision trees are compiled once per listed access.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Packet.Fragments (fee)

variable {A : Type} {src : A → Bits} {past : A → Option Bits} {r : Round}
  {bound depth : Nat}

private theorem inside {j : Nat} {xs : List Nat} (hj : j ∈ xs) :
    j ≤ xs.foldr Nat.max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

public theorem pin_list
    (hit : ∀ j ∈ accesses r, ∃ k, k ≤ bound ∧
      ∀ u bs, past u = some bs → wire (src u) k = wire bs j) :
    ∃ pins : List Nat, (∀ k ∈ pins, k ≤ bound) ∧
      ∀ u bs, past u = some bs → ∀ j ∈ accesses r,
        wire (pins.map (wire (src u))) j = wire bs j := by
  have total (j : Nat) : ∃ k, k ≤ bound ∧ (j ∈ accesses r →
      ∀ u bs, past u = some bs → wire (src u) k = wire bs j) := by
    by_cases hj : j ∈ accesses r
    · obtain ⟨k,hk,eq⟩ := hit j hj
      exact ⟨k,hk,fun _ => eq⟩
    exact ⟨0,Nat.zero_le _,fun h => False.elim (hj h)⟩
  let pin := fun j => (total j).choose
  let span := (accesses r).foldr Nat.max 0 + 1
  refine ⟨(List.range span).map pin,?_,?_⟩
  · intro k hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    exact (total j).choose_spec.1
  intro u bs hu j hj
  have le : j < (List.range span).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (inside hj)
  rw [wire,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem le,
    List.getElem_range]
  exact (total j).choose_spec.2 hj u bs hu

private theorem clipped_fee (bound : Nat) (code : Code) :
    fee (clean bound code) ≤ 2 * code.length * (natBits bound).length := by
  induction code with
  | nil => exact Nat.zero_le _
  | cons g rest ih =>
    have a := Authority.Extract.Replay.bits_mono (Nat.min_le_left bound g.1)
    have b := Authority.Extract.Replay.bits_mono (Nat.min_le_left bound g.2)
    simp only [fee,Registers.operands,clean,List.map_cons,List.flatMap_cons,List.cons_append,
      List.nil_append,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_mul] at ih ⊢
    omega

private theorem produced (xs : Bits) (base : Code) :
    (gates xs base).length = xs.length + 2 + base.length := by
  have aux (bits : Bits) (code : Code) :
      (Authority.Lookup.run bits code).length = bits.length + code.length := by
    induction code generalizing bits with
    | nil => rfl
    | cons p ps ih =>
      rw [Authority.Lookup.run,List.foldl_cons,← Authority.Lookup.run,ih,
        List.length_cons,List.length_cons]
      omega
  exact aux (false :: true :: xs) base

public theorem pin_decisions (base : Code)
    (space : ∀ u, (src u).length + 2 + base.length + gatesFor depth * (accesses r).length ≤ bound)
    (hit : ∀ j ∈ accesses r, BitsTest.Reads (fun u => gates (src u) base)
      (fun u => wire ((past u).getD []) j) depth (fun u => (past u).isSome)) :
    ∃ (rest : Code) (pins : List Nat),
      rest.length ≤ gatesFor depth * (accesses r).length ∧
      fee rest ≤ 2 * (gatesFor depth * (accesses r).length) * (natBits bound).length ∧
      (∀ k ∈ pins, k ≤ bound) ∧ ∀ u bs, past u = some bs → ∀ j ∈ accesses r,
        wire (pins.map (wire (gates (src u) (base ++ rest)))) j = wire bs j := by
  let col : Nat → Bit A := fun j =>
    ⟨fun u => (past u).isSome,fun u => wire ((past u).getD []) j⟩
  have easy : Simple (fun u => gates (src u) base) ((accesses r).map col) depth := by
    intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact hit j hj
  obtain ⟨rest,len,vis⟩ := Authority.Machine.compute_suffix (input := src) base easy
  rw [List.length_map] at len
  have get (j : Nat) (hj : j ∈ accesses r) : ∃ k, k ≤ bound ∧ ∀ u bs, past u = some bs →
      wire (gates (src u) (base ++ clean bound rest)) k = wire bs j := by
    obtain ⟨k,see⟩ := vis (col j) (List.mem_map_of_mem hj)
    refine ⟨min bound k,Nat.min_le_left _ _,?_⟩
    intro u bs hu
    have room : (gates (src u) base).length + rest.length ≤ bound := by
      rw [produced]
      exact Nat.le_trans (Nat.add_le_add_left len _) (space u)
    obtain ⟨agree,le⟩ := BitsTest.same_run _ _ room
    have append (c : Code) : gates (src u) (base ++ c) =
        Authority.Lookup.run (gates (src u) base) c := run_append _ _ _
    rw [append,agree,BitsTest.safe le,← append]
    have value := see u (by simp only [col,hu,Option.isSome_some])
    simpa only [col,hu,Option.getD_some] using value
  obtain ⟨pins,small,same⟩ := pin_list (r := r) (src := fun u =>
    gates (src u) (base ++ clean bound rest)) (past := past) get
  exact ⟨clean bound rest,pins,by rw [clean,List.length_map]; exact len,
    Nat.le_trans (clipped_fee _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ len)),small,same⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
