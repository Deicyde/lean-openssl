module

public import TlsAuthentication.Foundations.TranscriptTransfer
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.GeneratorProbe

/-!
# Detecting a byte interval in the first ClientHello random

One test covers all choices of the remaining bytes. Only the success flag
and the selected bits are read. The width is the number of bits before
the oracle reply. A failed reply cannot be mistaken for success.
-/

namespace TlsAuthentication.Foundations.Generator.Window
open Targets Composition Circuit Spec.TlsConn Authority.Lookup

@[expose] public def raw (bs : Bytes) : Bits :=
  bs.flatMap fun b => (List.range 8).map b.toNat.testBit

@[expose] public def part (start n : Nat) (bs : Bytes) := (bs.drop start).take n

@[expose] public def indices (width start n : Nat) : List Nat :=
  width :: (List.range (8*n)).map (fun j => width + 14 + 8*start + j)

@[expose] public def rows (xs : List Bytes) : List Row :=
  xs.map fun bs => (true :: raw bs, [1])

@[expose] public def code (width start n : Nat) (xs : List Bytes) :=
  rewire (indices width start n) 0 (network (1+8*n) (rows xs) 0 1)

@[expose] public def final (width start n : Nat) (xs : List Bytes) : Oracle.Instruction :=
  ⟨⟨code width start n xs,#v[0,0,0],[],[],[]⟩,⟨[],#v[0,0,0],[],[],[]⟩⟩

variable {aux : Bits} {width start n : Nat} {xs : List Bytes} {bs : Bytes}

private theorem membership (input : Bits) :
    Oracle.guess (Oracle.eval (final width start n xs) input) ↔
      ∃ t ∈ xs, Agrees (1+8*n) ((indices width start n).map (wire input)) (true :: raw t) := by
  have low : Oracle.guess (Oracle.eval (final width start n xs) input) ↔
      wire (gates input (code width start n xs)) 0 = true := by
    change readNat (gates input (code width start n xs)) [0,0,0] % 2 = 1 ↔ _
    simp only [readNat, List.foldr_cons, List.foldr_nil]
    cases wire (gates input (code width start n xs)) 0 <;> decide
  rw [low,code,rewire_wire _ _ _ _ (by omega)]
  have test := network_correct (1+8*n) (rows xs)
    ((indices width start n).map (wire input)) 0 1 0 (by decide)
  rw [Nat.mul_zero,Nat.zero_add] at test
  refine Iff.trans test ?_
  constructor
  · rintro ⟨p,hp,eq,_⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact ⟨t,ht,eq⟩
  · rintro ⟨t,ht,eq⟩
    exact ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,eq,(by decide +kernel : outputBit 0 [1] = true)⟩

private theorem first (size : aux.length = width) (b : Bool) (tail : Bits) :
    wire ((indices width start n).map (wire (aux ++ b :: tail))) 0 = b := by
  change wire (aux ++ b :: tail) width = b
  rw [wire,List.getElem?_append_right (by omega),size,Nat.sub_self]
  rfl

public theorem rejects (size : aux.length = width) :
    ¬ Oracle.guess (Oracle.eval (final width start n xs) (aux ++ [false])) := by
  intro yes
  obtain ⟨t,_,same⟩ := (membership _).mp yes
  have eq := same 0 (by omega)
  rw [first size] at eq
  exact Bool.false_ne_true eq

private theorem selected (size : aux.length = width) (len : bs.length = 32)
    (inside : start+n ≤ 32) (j : Nat) (hj : j < 8*n) :
    wire ((indices width start n).map (wire (aux ++ true :: octets bs))) (j+1) =
      wire (raw (part start n bs)) j := by
  let pre := aux ++ true :: (natBits 32 ++ raw (bs.take start))
  have pl : pre.length = width + 14 + 8*start := by
    simp only [pre,raw,List.length_append,size,List.length_cons,Probe.raw_length,
      List.length_take_of_le (show start ≤ bs.length by omega),
      show (natBits 32).length = 13 by rfl]
    omega
  have cut : aux ++ true :: octets bs =
      pre ++ (raw (part start n bs) ++ raw ((bs.drop start).drop n)) := by
    simp only [pre,octets,vectorBits,len,part,raw,List.append_assoc,List.cons_append,
      ← List.flatMap_append,List.take_append_drop]
  have enough : j < (raw (part start n bs)).length := by
    rw [raw,Probe.raw_length,part,List.length_take_of_le (by rw [List.length_drop]; omega)]
    exact hj
  unfold indices
  rw [List.map_cons,wire,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_map,
    List.getElem?_range hj]
  change wire (aux ++ true :: octets bs) (width + 14 + 8*start + j) = _
  rw [cut,wire,List.getElem?_append_right (by omega),pl,Nat.add_sub_cancel_left,
    List.getElem?_append_left enough]
  rfl

private theorem decode {x t : Bytes} (lx : x.length = n) (lt : t.length = n)
    (same : Agrees (8*n) (raw x) (raw t)) : x = t := by
  have eq : raw x = raw t := by
    apply List.ext_getElem
    · rw [raw,raw,Probe.raw_length,Probe.raw_length,lx,lt]
    · intro i hi hj
      have h := same i (by rwa [raw,Probe.raw_length,lx] at hi)
      simpa only [wire,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using h
  have full : octets x = octets t := by
    change natBits x.length ++ raw x = natBits t.length ++ raw t
    rw [lx,lt,eq]
  exact (ReplayInput.octetList (x := x) (y := t) (a := []) (b := [])
    (by rw [full]; intro; rfl)).1

public theorem accepts (size : aux.length = width) (len : bs.length = 32)
    (inside : start+n ≤ 32) (lengths : ∀ t ∈ xs, t.length = n) :
    reads (final width start n xs) aux bs ↔ part start n bs ∈ xs := by
  rw [reads,membership]
  constructor
  · rintro ⟨t,ht,same⟩
    have eq : part start n bs = t := by
      refine decode (by rw [part,List.length_take_of_le (by rw [List.length_drop]; omega)])
        (lengths _ ht) ?_
      intro i hi
      rw [← selected size len inside i hi]
      exact same (i+1) (by omega)
    rwa [eq]
  · intro mem
    refine ⟨_,mem,?_⟩
    rintro (_ | i) hi
    · rw [first size]; rfl
    · exact selected size len inside i (by omega)

end TlsAuthentication.Foundations.Generator.Window
