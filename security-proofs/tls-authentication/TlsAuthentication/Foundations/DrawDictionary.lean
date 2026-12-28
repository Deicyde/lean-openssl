module

public import TlsAuthentication.Foundations.DrawCases
public import TlsAuthentication.Foundations.MoveTable
public import TlsAuthentication.Foundations.ReplayInput
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.GeneratorMatchWire
import all TlsAuthentication.Foundations.ReplayInputBits

/-!
# A first-draw detector with variable-length auxiliary inputs

The table stores complete successful inputs. The circuit observes wires
up to the endpoint bound. Self-delimitation separates the last reply
from the credentials and service tape, without a common input length.
-/

namespace TlsAuthentication.Foundations.Generator.Dictionary
open Targets Circuit Composition Spec.TlsConn Authority.Lookup

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {u v : Ω} {x y : Bits}

@[expose] public def width (q : Resources) := 10*q.endpoint + 273
@[expose] public def rows (xs : List Bits) : List Row := xs.map fun bs => (bs,[1])
@[expose] public def final (q : Resources) (xs : List Bits) : Oracle.Instruction :=
  ⟨⟨network (width q) (rows xs) 0 1,#v[0,0,0],[],[],[]⟩,⟨[],#v[0,0,0],[],[],[]⟩⟩

@[expose] public def price (q : Resources) (n : Nat) : Nat :=
  let count := stride (width q) * n + stride n * 1
  1194 + addressCost (2*count) (count + width q + 2)

public theorem priced (cost : Adequate d plan en q) (xs : List Bits) :
    Oracle.Eligible ⟨price q xs.length,q.draws,q.draws⟩ (detector (final q xs)) := by
  let code := network (width q) (rows xs) 0 1
  let count := stride (width q) * xs.length + stride xs.length * 1
  have len : code.length = count := by rw [network_length,rows,List.length_map]
  have paid : indicesSize (code.flatMap fun g => [g.1,g.2]) ≤
      addressCost (2*count) (count + width q + 2) := by
    apply cost_le
    · rw [operand_length,len]
    · intro i hi
      obtain ⟨p,mem,addr⟩ := List.mem_flatMap.mp hi
      have uses := network_uses (width q) (rows xs) 0 1 p mem
      rw [rows,List.length_map] at uses
      simp only [List.mem_cons, List.not_mem_nil, or_false] at addr
      rcases addr with rfl | rfl
      · exact uses.1
      · exact uses.2
  have zeros : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := rfl
  have empty : indicesSize [] = 3 := rfl
  have query := Oracle.CopyMove.size_le 1 (Probe.request 1)
  change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size ≤ 5*1+31*(32+0)+148 at query
  constructor
  · exact Nat.le_trans (by decide : 1 ≤ 4096) cost.draws
  · change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size + 0 +
      (final q xs).size ≤ price q xs.length
    simp only [final,Oracle.Instruction.size,Circuit.Round.size,zeros,empty,List.flatMap_nil,price]
    simp only [Oracle.Instruction.size,Circuit.Round.size] at query
    unfold code count at paid
    omega

public theorem eligible (cost : Adequate d plan en q) {xs : List Bits}
    (fits : price q xs.length ≤ q.work) : Oracle.Eligible q.generator (detector (final q xs)) := by
  exact ⟨(priced cost xs).1,Nat.le_trans (priced cost xs).2 fits⟩

public theorem accept {xs : List Bits} (input : Bits) :
    Oracle.guess (Oracle.eval (final q xs) input) ↔
      ∃ bs ∈ xs, Agrees (width q) input bs := by
  have test := network_correct (width q) (rows xs) input 0 1 0 (by decide)
  rw [Nat.mul_zero,Nat.zero_add] at test
  have bit : Oracle.guess (Oracle.eval (final q xs) input) ↔
      wire (gates input (network (width q) (rows xs) 0 1)) 0 = true := by
    change readNat (gates input (network (width q) (rows xs) 0 1)) [0,0,0] % 2 = 1 ↔ _
    simp only [readNat,List.foldr_cons,List.foldr_nil]
    cases wire (gates input (network (width q) (rows xs) 0 1)) 0 <;> decide
  rw [bit,test]
  constructor
  · rintro ⟨p,hp,eq,_⟩
    obtain ⟨bs,mem,rfl⟩ := List.mem_map.mp hp
    exact ⟨bs,mem,eq⟩
  · rintro ⟨bs,mem,eq⟩
    exact ⟨(bs,[1]),List.mem_map.mpr ⟨bs,mem,rfl⟩,eq,(by decide +kernel : outputBit 0 [1] = true)⟩

public theorem success_length {bs : Bytes} (ok : bs.length = 32) :
    (true :: octets bs).length ≤ 270 := by
  rw [List.length_cons,Match.length32 bs ok]
  decide

/-- A successful readout cannot come from another public configuration,
another credential map, different service randomness or another reply. -/
public theorem decode (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (lx : x.length ≤ 270) (ly : y.length ≤ 270)
    (same : Agrees (width q) (Probe.aux d plan en u ++ x) (Probe.aux d plan en v ++ y)) :
    d.publicInput u = d.publicInput v ∧
    d.server.credential (d.initial u) = d.server.credential (d.initial v) ∧
    serviceTape d plan u = serviceTape d plan v ∧ ReplayInput.Same x y := by
  have full : ReplayInput.Same (Probe.aux d plan en u ++ x) (Probe.aux d plan en v ++ y) := by
    intro i
    by_cases lo : i < width q
    · exact same i lo
    · have a := Probe.width_bound env.cost hu
      have b := Probe.width_bound env.cost hv
      unfold width at lo
      rw [wire,wire,List.getElem?_eq_none (by rw [List.length_append]; omega),
        List.getElem?_eq_none (by rw [List.length_append]; omega)]
  rw [Probe.aux,Probe.aux,List.append_assoc,List.append_assoc] at full
  obtain ⟨pub,keys,tail⟩ := env.registry.replay_prefix hu hv full
  exact ⟨pub,keys,ReplayInput.octetList tail⟩

public theorem nonce_eq {bs bs' : Bytes}
    (h : ReplayInput.Same (true :: octets bs) (true :: octets bs')) : bs = bs' :=
  (ReplayInput.octetList (a := []) (b := []) (x := bs) (y := bs')
    (by rw [List.append_nil,List.append_nil]; exact fun i => h (i+1))).1

end TlsAuthentication.Foundations.Generator.Dictionary
