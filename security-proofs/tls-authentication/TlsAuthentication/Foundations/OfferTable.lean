module

public import TlsAuthentication.Foundations.OfferSelected
import all TlsAuthentication.Foundations.GeneratorProbe
public import TlsAuthentication.Foundations.MoveTable
public import TlsAuthentication.Foundations.ReplayInput
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.GeneratorMatchWire
import all TlsAuthentication.Foundations.ReplayInputBits

/-! # A fixed circuit recognizing exact full offer observations

Bound the width of every ideal response, including early termination.
The maximum length of the stored keys pays for the other side. There is
no alignment or fixed-length restriction on enrollment or service data.
-/

namespace TlsAuthentication.Foundations.Generator.Offer
open Targets Circuit Composition Spec.TlsConn Authority.Lookup

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {v : Ω}

private theorem ideal_size (rs : List Receipt) (bs : Bytes) :
    (responses true bs rs).length ≤ 10 * volume rs + 4 * rs.length := by
  induction rs generalizing bs with
  | nil => simp [responses]
  | cons x xs ih =>
    have next := ih (bs.drop x.count)
    have frame := Probe.header_bound (bs.take x.count).length
    rw [responses,List.length_append,List.length_cons,
      show volume (x :: xs) = x.count + volume xs from rfl]
    simp only [answer,↓reduceIte,List.length_cons,octets,vectorBits,List.length_append,
      Probe.raw_length]
    rw [List.length_take] at frame ⊢
    omega

private theorem ideal_limit (env : Conditional.Environment d plan en q)
    (hv : d.law.support v) (n : Nat) (bs : Bytes) :
    (supplied d plan en v n bs).length ≤ 10*q.endpoint + 140000 := by
  let rs := schedule (d.publicInput v).cfg
  have pre := Probe.width_bound env.cost hv
  have bound := ideal_size (rs.take n) bs
  have le : volume (rs.take n) ≤ volume rs := by
    have h : volume (rs.take n) + volume (rs.drop n) = volume rs := by
      rw [volume,volume,← List.sum_append,← List.map_append,List.take_append_drop]
      rfl
    omega
  have len : rs.length ≤ 429 := (schedule_size (env.framing _ hv)).1
  have count : volume rs ≤ 13824 := (schedule_size (env.framing _ hv)).2
  change (Probe.aux d plan en v ++ masked rs n bs).length ≤ _
  rw [List.length_take] at bound
  rw [masked,List.length_append,List.length_append,List.length_replicate]
  omega

@[expose] public def height : List Bits → Nat
  | [] => 0
  | k :: ks => max k.length (height ks)

private theorem tall {k : Bits} {ks : List Bits} (h : k ∈ ks) : k.length ≤ height ks := by
  induction ks with
  | nil => cases h
  | cons z zs ih =>
    rw [height]
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

@[expose] public def width (q : Resources) (xs : List Bits) :=
  max (10*q.endpoint + 140000) (height xs)
@[expose] public def rows (xs : List Bits) : List Row := xs.map fun bs => (bs,[1])
@[expose] public def final (q : Resources) (xs : List Bits) : Oracle.Instruction :=
  ⟨⟨network (width q xs) (rows xs) 0 1,#v[0,0,0],[],[],[]⟩,⟨[],#v[0,0,0],[],[],[]⟩⟩

@[expose] public def price (q : Resources) (xs : List Bits) : Nat :=
  let count := stride (width q xs) * xs.length + stride xs.length * 1
  494240 + addressCost (2*count) (count + width q xs + 2)

public theorem priced (q : Resources) (xs : List Bits) :
    (final q xs).size + 494181 ≤ price q xs := by
  let code := network (width q xs) (rows xs) 0 1
  let count := stride (width q xs) * xs.length + stride xs.length * 1
  have len : code.length = count := by rw [network_length,rows,List.length_map]
  have paid : indicesSize (code.flatMap fun g => [g.1,g.2]) ≤
      addressCost (2*count) (count + width q xs + 2) := by
    apply cost_le
    · rw [operand_length,len]
    · intro i hi
      obtain ⟨p,mem,addr⟩ := List.mem_flatMap.mp hi
      have uses := network_uses (width q xs) (rows xs) 0 1 p mem
      rw [rows,List.length_map] at uses
      simp only [List.mem_cons, List.not_mem_nil, or_false] at addr
      rcases addr with rfl | rfl
      · exact uses.1
      · exact uses.2
  have zeros : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := rfl
  have empty : indicesSize [] = 3 := rfl
  simp only [final,Oracle.Instruction.size,Circuit.Round.size,zeros,empty,List.flatMap_nil,price]
  unfold code count at paid
  omega

public theorem accept {xs : List Bits} (input : Bits) :
    Oracle.guess (Oracle.eval (final q xs) input) ↔
      ∃ bs ∈ xs, Agrees (width q xs) input bs := by
  have test := network_correct (width q xs) (rows xs) input 0 1 0 (by decide)
  rw [Nat.mul_zero,Nat.zero_add] at test
  have bit : Oracle.guess (Oracle.eval (final q xs) input) ↔
      wire (gates input (network (width q xs) (rows xs) 0 1)) 0 = true := by
    change readNat (gates input (network (width q xs) (rows xs) 0 1)) [0,0,0] % 2 = 1 ↔ _
    simp only [readNat,List.foldr_cons,List.foldr_nil]
    cases wire (gates input (network (width q xs) (rows xs) 0 1)) 0 <;> decide
  rw [bit,test]
  constructor
  · rintro ⟨p,hp,eq,_⟩
    obtain ⟨bs,mem,rfl⟩ := List.mem_map.mp hp
    exact ⟨bs,mem,eq⟩
  · rintro ⟨bs,mem,eq⟩
    exact ⟨(bs,[1]),List.mem_map.mpr ⟨bs,mem,rfl⟩,eq,(by decide +kernel : outputBit 0 [1] = true)⟩

public theorem read {n : Nat} {bs : Bytes} {ks : List Bits}
    (env : Conditional.Environment d plan en q) (hv : d.law.support v)
    (yes : Oracle.guess (Oracle.eval (final q ks) (supplied d plan en v n bs))) :
    ∃ key ∈ ks, ReplayInput.Same key (supplied d plan en v n bs) := by
  obtain ⟨key,hk,agree⟩ := (accept _).mp yes
  have left : key.length ≤ width q ks := Nat.le_trans (tall hk) (Nat.le_max_right _ _)
  have right : (supplied d plan en v n bs).length ≤ width q ks :=
    Nat.le_trans (ideal_limit env hv _ _) (Nat.le_max_left _ _)
  exact ⟨key,hk,Authority.ReplayTable.extend_wires left right (fun i hi => (agree i hi).symm)⟩

end TlsAuthentication.Foundations.Generator.Offer
