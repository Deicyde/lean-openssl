module

public import TlsAuthentication.Foundations.SignLinearReply
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.DrawCapacity
import all TlsAuthentication.Foundations.Lookup

/-!
# Composing the shared passive layers

The circuit is built once for a family of runs. Each prefix position
must have one common reply length. The tags, counts, payload contents
and register values can vary. No condition on the fan-out of the
original NAND graph is needed.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Circuit Source Authority

variable {A : Type} {b : Board A} {past live : A → Bits} {width : Nat}

@[expose] public def prefixFee (rs : Program) : Nat :=
  (rs.map fun r => r.code.length + replyFee r).sum

@[expose] public def gatesNeeded (rs : Program) (r : Round) := prefixFee rs + r.code.length

private theorem round_fee (r : Round) : r.code.length + replyFee r ≤ 4*r.size := by
  have pairs := Generator.cost (r.code.flatMap fun p => [p.1,p.2])
  rw [Lookup.operand_length] at pairs
  have tag := Generator.cost r.tag.toList
  rw [Vector.length_toList] at tag
  have count := Generator.cost r.count
  have arg := Generator.cost r.argument
  unfold replyFee Round.size
  omega

public theorem linear (rs : Program) (r : Round) :
    gatesNeeded rs r ≤ 4*size rs + r.code.length := by
  unfold gatesNeeded prefixFee size
  induction rs with
  | nil => simp
  | cons s rs ih =>
    have fee := round_fee s
    simp only [List.map_cons,List.sum_cons]
    omega

@[expose] public def Uniform (rs : Program) (past : A → Bits) : Prop :=
  ∀ i r, rs[i]? = some r → ∃ n, ∀ u,
    let xs := Passive.compute (rs.take i) (past u)
    (2 ≤ control r xs ∧ control r xs < 5) ∧ (Passive.response r xs).length = n

public theorem layers (rs : Program) (base : b.constants) (available : b.reads past)
    (span : ∀ u, (past u).length = width) (uniform : Uniform rs past) :
    ∃ c, Extends b c (prefixFee rs) ∧ c.reads (fun u => Passive.compute rs (past u)) := by
  induction rs generalizing b past width with
  | nil => exact ⟨b,same _ _,available⟩
  | cons r rs ih =>
    obtain ⟨n,ok⟩ := uniform 0 r rfl
    have pass (u) : 2 ≤ control r (past u) ∧ control r (past u) < 5 := (ok u).1
    have len (u) : (Passive.response r (past u)).length = n := (ok u).2
    obtain ⟨mid,first,answer⟩ := layer base available pass len
    let next := fun u => past u ++ Passive.response r (past u)
    have size (u) : (next u).length = width+n := by
      simp only [next,List.length_append,span,len]
    have tail : Uniform rs next := by
      intro i s found
      obtain ⟨k,eq⟩ := uniform (i+1) s found
      exact ⟨k,eq⟩
    have ready : mid.reads next := (first.bits available).append answer span
    obtain ⟨c,more,endState⟩ := ih (first.consts base) ready size tail
    exact ⟨c,first.then_do more,endState⟩

@[expose] public def start (live : A → Bits) (width : Nat) : Board A :=
  ⟨fun u => false :: true :: live u,width+1⟩

public theorem fixed (live : A → Bits) (width : Nat) : (start live width).constants := by
  intro bit
  cases bit with
  | false => exact ⟨0,Nat.zero_le _,fun _ => rfl⟩
  | true => exact ⟨1,by simp [start],fun _ => rfl⟩

public theorem initial (span : ∀ u, (past u).length = width)
    (init : ∀ u, ∃ suffix, live u = past u ++ suffix) : (start live width).reads past := by
  intro i
  by_cases inside : i < width
  · refine ⟨i+2,by simp only [start]; omega,?_⟩
    intro u
    obtain ⟨tail,eq⟩ := init u
    change wire (live u) i = _
    rw [eq,wire,List.getElem?_append_left (by rw [span]; exact inside)]
    rfl
  apply (fixed live width false).congr
  intro u
  rw [wire,List.getElem?_eq_none (by rw [span]; omega)]
  rfl

public theorem compile (rs : Program) (r : Round) (span : ∀ u, (past u).length = width)
    (init : ∀ u, ∃ suffix, live u = past u ++ suffix) (uniform : Uniform rs past) :
    ∃ (code : Lookup.Code) (pin : Nat → Nat),
      code.length ≤ gatesNeeded rs r ∧ Lookup.Uses code (width+1+code.length) ∧
      (∀ j, pin j ≤ width+1+code.length) ∧
      ∀ u j, wire (gates (live u) code) (pin j) =
        wire (gates (Passive.compute rs (past u)) r.code) j := by
  have base := fixed live width
  obtain ⟨mid,first,more⟩ := layers rs base (initial span init) span uniform
  obtain ⟨endState,last,regs⟩ := evaluate (first.consts base) more r
  obtain ⟨code,rfl,len,usage⟩ := first.then_do last
  exact ⟨code,fun j => (regs j).choose,len,usage,fun j => (regs j).choose_spec.1,
    fun u j => (regs j).choose_spec.2 u⟩

end TlsAuthentication.Foundations.Signatures.Order.Linear
