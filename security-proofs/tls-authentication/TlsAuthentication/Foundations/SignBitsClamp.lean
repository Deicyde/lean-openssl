module

public import TlsAuthentication.Foundations.SignBitsLogic
public import TlsAuthentication.Foundations.SignOnlineLast
import all TlsAuthentication.Foundations.SignOnlineAddress
import all TlsAuthentication.Foundations.Lookup

/-! # Charge the actual wire addresses in a compiled round

Out-of-range reads are zero even on histories of unequal length. Replace
every address beyond the largest reachable register by that same zero
read. This applies to gate operands, lengths, both tags and packet bits.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

variable {n : Nat}

@[expose] public def cap (n : Nat) : Nat := 2*(n*n)+2

@[expose] public def clean (b : Nat) (code : Code) : Code :=
  code.map fun p => (min b p.1,min b p.2)

@[expose] public def clip (b : Nat) (r : Round) : Round where
  code := clean b r.code
  tag := r.tag.map (min b)
  argument := r.argument.map (min b)
  count := r.count.map (min b)
  packet := r.packet.map (Vector.map (min b))

private theorem safe {xs : Bits} {b : Nat} (bound : xs.length ≤ b) (i : Nat) :
    wire xs (min b i) = wire xs i := by
  rcases Nat.le_total b i with le | le
  · rw [Nat.min_eq_left le,wire,wire,List.getElem?_eq_none bound,
      List.getElem?_eq_none (Nat.le_trans bound le)]
  rw [Nat.min_eq_right le]

private theorem same_run {b : Nat} (xs : Bits) (code : Code)
    (bound : xs.length + code.length ≤ b) :
    run xs (clean b code) = run xs code ∧ (run xs code).length ≤ b := by
  induction code generalizing xs with
  | nil => exact ⟨rfl,bound⟩
  | cons p ps ih =>
    rw [List.length_cons] at bound
    simp only [clean,List.map_cons,Authority.Lookup.run,List.foldl_cons,
      safe (xs := xs) (b := b) (by omega)]
    exact ih _ (by rw [List.length_cons]; omega)

private theorem same_word {xs : Bits} {b : Nat} (bound : xs.length ≤ b) (is : List Nat) :
    readNat xs (is.map (min b)) = readNat xs is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,readNat,List.foldr_cons,safe bound] at ih ⊢
    rw [ih]

private theorem same_output {r : Round} {xs : Bits} {b : Nat}
    (bound : (false :: true :: xs).length + r.code.length ≤ b) :
    let before := gates xs r.code
    let after := gates xs (clip b r).code
    readNat after (clip b r).tag.toList = readNat before r.tag.toList ∧
    readNat after (clip b r).argument = readNat before r.argument ∧
    Oracle.payload after (clip b r) = Oracle.payload before r := by
  obtain ⟨eq,size⟩ := same_run _ _ bound
  change gates xs (clean b r.code) = gates xs r.code at eq
  change (gates xs r.code).length ≤ b at size
  simp only [clip,eq,Vector.toList_map,same_word size,Oracle.payload,
    ← List.map_take,List.map_map,Function.comp_def,true_and]

public theorem height (low : 2^24 ≤ n) : (natBits (cap n)).length ≤ 4*n.log2+11 := by
  have nn : n ≤ n*n := Nat.le_mul_of_pos_left _ (by omega)
  have lt : n < 2^(n.log2+1) := Nat.lt_log2_self
  have mult := Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < n)
  have mult' := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < 2^(n.log2+1))
  have le : (cap n).log2 < n.log2+1+(n.log2+1)+1+1 := by
    apply (Nat.log2_lt (by unfold cap; omega : cap n ≠ 0)).mpr
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_add]
    unfold cap
    omega
  rw [Online.bits]
  omega

private theorem price (low : 2^24 ≤ n) (is : List Nat)
    (ok : ∀ i ∈ is, i ≤ cap n) :
    indicesSize is ≤ is.length * (4*n.log2+13)+3 := by
  refine Nat.le_trans (cost_le is _ _ rfl ok) ?_
  unfold addressCost
  have h := Nat.mul_le_mul_left is.length (height low)
  have head := Nat.log2_le_self is.length
  rw [Online.bits is.length,show 4*n.log2+13 = 4*n.log2+11+2 by omega,Nat.mul_add is.length _ 2]
  omega

private theorem small_map (low : 2^24 ≤ n) (is : List Nat) :
    indicesSize (is.map (min (cap n))) ≤ is.length * (4*n.log2+13)+3 := by
  have h := price low (is.map (min (cap n))) (by
    intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.min_le_left _ _)
  rwa [List.length_map] at h

private theorem payload_size (ps : List (Vector Nat 8)) :
    (ps.flatMap Vector.toList).length = 8 * ps.length := by
  induction ps with
  | nil => rfl
  | cons v ps ih =>
    rw [List.flatMap_cons,List.length_append,Vector.length_toList,ih,List.length_cons,Nat.mul_succ]
    omega

@[expose] public def fields (r : Round) : Nat :=
  3 + r.argument.length + r.count.length + 8*r.packet.length

private theorem paid (low : 2^24 ≤ n) (r : Round) :
    (clip (cap n) r).size ≤
      (2*r.code.length + fields r)*(4*n.log2+13)+15 := by
  have a := price low ((clean (cap n) r.code).flatMap (fun p => [p.1,p.2])) (by
    intro i h
    obtain ⟨p,mem,here⟩ := List.mem_flatMap.mp h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl <;> exact Nat.min_le_left _ _)
  rw [operand_length,clean,List.length_map] at a
  have tag := small_map low r.tag.toList
  rw [Vector.length_toList] at tag
  have arg := small_map low r.argument
  have count := small_map low r.count
  have ps := small_map low (r.packet.flatMap Vector.toList)
  rw [payload_size] at ps
  have packets : ((r.packet.map (Vector.map (min (cap n)))).flatMap Vector.toList) =
      (r.packet.flatMap Vector.toList).map (min (cap n)) := by
    simp only [List.flatMap_map,List.map_flatMap,Vector.toList_map]
  simp only [Round.size,clip,Vector.toList_map,packets,clean,fields,Nat.add_mul]
  omega

@[expose] public def bill (n cost count : Nat) :=
  (2*cost + count)*(4*n.log2+13)+15

@[expose] public def trimmed (n : Nat) (m : Oracle.Instruction) : Oracle.Instruction :=
  ⟨clip (cap n) m.first,clip (cap n) m.second⟩

public theorem trim_size {cost count : Nat} {r : Round} (low : 2^24 ≤ n)
    (code : r.code.length ≤ cost) (parts : fields r ≤ count) :
    (clip (cap n) r).size ≤ bill n cost count :=
  Nat.le_trans (paid low r) (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.mul_le_mul_left _ code) parts)) _)

public theorem trim_eval {m : Oracle.Instruction} {input : Bits}
    (len : input.length ≤ n*n)
    (left : m.first.code.length ≤ n*n) (right : m.second.code.length ≤ n*n) :
    Oracle.eval (trimmed n m) input = Oracle.eval m input := by
  have first := same_output (r := m.first) (b := cap n) (xs := input)
    (by rw [List.length_cons,List.length_cons];unfold cap;omega)
  have second := same_output (r := m.second) (b := cap n) (xs := input)
    (by rw [List.length_cons,List.length_cons];unfold cap;omega)
  dsimp only at first second
  simp only [Oracle.eval,trimmed,first.1,first.2.1,first.2.2,second.2.2]

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
