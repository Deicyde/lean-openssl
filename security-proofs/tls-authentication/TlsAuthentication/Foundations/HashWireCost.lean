module

public import TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.CaExactWires

/-!
# Rewiring complete network rounds to the transcript challenge

The constants occupy positions zero and one. The encoded 32-byte input
uses positions two to 270 inclusive. An operand that changes has original
address at least two. Even after moving it to the end of this challenge,
its encoded length grows by at most a factor of six.
-/

namespace TlsAuthentication.Foundations.Origins.HashWire
open Targets Circuit Authority Authority.Lookup Authority.Exact

@[expose] public def Allowed (pins : List Nat) : Prop := ∀ i ∈ pins, i ≤ 270

private theorem bits_cost {i j : Nat} (floor : 2 ≤ i) (le : j ≤ i+270) :
    (natBits j).length ≤ 6 * (natBits i).length := by
  have low : 1 ≤ i.log2 := (Nat.le_log2 (by omega : i ≠ 0)).mpr floor
  have top : j.log2 ≤ i.log2 + 9 := by
    by_cases zero : j = 0
    · subst j; rw [show Nat.log2 0 = 0 by rfl]; omega
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt zero).mpr
    have high : i < 2^(i.log2+1) := Nat.lt_log2_self
    rw [show (i.log2 + 9).succ = (i.log2 + 1) + 9 by omega,Nat.pow_add]
    omega
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,List.length_map,List.length_range]
  omega

variable {pins : List Nat}

private theorem charge (ok : Allowed pins) (n i : Nat) :
    (natBits (atGate pins n i)).length ≤ 6 * (natBits i).length := by
  unfold atGate
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  apply bits_cost (by omega)
  cases h : pins[i-(n+2)]? with
  | none => simp only [Option.getD_none]; omega
  | some p =>
    have le := ok p (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    omega

private def Charged (a b : List Nat) : Prop :=
  a.length = b.length ∧
    (a.map fun j => (natBits j).length).sum ≤ 6 * (b.map fun j => (natBits j).length).sum

private theorem Charged.append {a b c e : List Nat} (h : Charged a b) (k : Charged c e) :
    Charged (a ++ c) (b ++ e) := by
  unfold Charged at *
  simp only [List.length_append,List.map_append,List.sum_append,Nat.mul_add]
  exact ⟨by rw [h.1,k.1],Nat.add_le_add h.2 k.2⟩

private theorem Charged.size {a b : List Nat} (h : Charged a b) :
    indicesSize a ≤ 6 * indicesSize b := by
  rw [indicesSize,indicesSize,h.1,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide)) h.2

private theorem read_cost (ok : Allowed pins) (n : Nat) (xs : List Nat) :
    Charged (xs.map (atGate pins n)) xs := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons j xs ih =>
    rw [List.map_cons]
    exact Charged.append (a := [atGate pins n j]) (b := [j])
      ⟨rfl,by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
        using charge ok n j⟩ ih

private def operands (code : Code) := code.flatMap fun g => [g.1,g.2]

private theorem code_cost (ok : Allowed pins) (n : Nat) (code : Code) :
    Charged (operands (relocate pins n code)) (operands code) := by
  induction code generalizing n with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons g gs ih => exact (read_cost ok n [g.1,g.2]).append (ih (n+1))

private theorem packet_cost (ok : Allowed pins) (n : Nat) (vs : List (Vector Nat 8)) :
    Charged ((vs.map (Vector.map (atGate pins n))).flatMap Vector.toList)
      (vs.flatMap Vector.toList) := by
  induction vs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons v vs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,Vector.toList_map]
    exact (read_cost ok n v.toList).append ih

@[expose] public def compile (pins : List Nat) (r : Round) : Round :=
  let f := atGate pins r.code.length
  ⟨relocate pins 0 r.code,r.tag.map f,r.argument.map f,r.count.map f,r.packet.map (Vector.map f)⟩

public theorem compile_size (ok : Allowed pins) (r : Round) :
    (compile pins r).size ≤ 6*r.size := by
  have code := (code_cost ok 0 r.code).size
  have tag := (read_cost ok r.code.length r.tag.toList).size
  have arg := (read_cost ok r.code.length r.argument).size
  have cnt := (read_cost ok r.code.length r.count).size
  have bytes := (packet_cost ok r.code.length r.packet).size
  unfold operands at code
  simp only [compile,Round.size,Vector.toList_map,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add code tag) arg) cnt) bytes

private theorem reads (pins : List Nat) (r : Round) (input : Bits) (is : List Nat) :
    readNat (gates input (relocate pins 0 r.code)) (is.map (atGate pins r.code.length)) =
      readNat (gates (tape pins input) r.code) is := by
  apply Exact.read_eq
  intro i
  have eq := Exact.run_eq pins 0 _ _ r.code (Exact.start pins input) i
  rw [Nat.zero_add] at eq
  exact eq

public theorem compile_payload (pins : List Nat) (r : Round) (input : Bits) :
    Oracle.payload (gates input (compile pins r).code) (compile pins r) =
      Oracle.payload (gates (tape pins input) r.code) r := by
  simp only [Oracle.payload,compile,reads,← List.map_take,List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply,Vector.toList_map,reads]

end TlsAuthentication.Foundations.Origins.HashWire
