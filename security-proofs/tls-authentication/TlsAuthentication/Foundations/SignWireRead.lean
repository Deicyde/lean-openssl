module

public import TlsAuthentication.Foundations.SignWireCost
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.Extract

/-!
# Wiring a signature move to arbitrary network registers

Each half runs a copy of a chosen network round. The new outputs can
read any gate, both constants and the original input. The count fields
can depend on the run, so the selected payload length can vary too.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Registers
open Targets Circuit Authority Authority.Lookup Authority.Exact Authority.Extract

/-- The widths apply only to the new register lists. There is no restriction
on how many inputs can influence the selected bits. -/
public structure Outputs (q : Resources) where
  tag : Vector Nat 3
  index : List Nat
  count : List Nat
  payload : List (Vector Nat 8)
  indexWidth : index.length ≤ q.endpoint.log2 + 1
  countWidth : count.length ≤ 16
  capacity : payload.length ≤ 65535

variable {q : Resources} {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω}

@[expose] public def Outputs.source (o : Outputs q) (r : Round) : Round :=
  ⟨r.code,o.tag,o.index,o.count,o.payload⟩

@[expose] public def Outputs.compile (o : Outputs q) (r : Round) (pins : List Nat) : Round :=
  let f := atGate pins r.code.length
  ⟨relocate pins 0 r.code,o.tag.map f,o.index.map f,o.count.map f,o.payload.map (Vector.map f)⟩

private theorem flat_map (f : Nat → Nat) (vs : List (Vector Nat 8)) :
    (vs.map (Vector.map f)).flatMap Vector.toList = (vs.flatMap Vector.toList).map f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,
      Vector.toList_map,ih]

public theorem Outputs.affordable (o : Outputs q) {n : Nat} (low : 2^24 ≤ q.endpoint)
    (width : n ≤ q.endpoint) (answers : Bits) {r : Round} (price : r.size ≤ q.endpoint) :
    (o.compile r (historyPins n answers)).size ≤ 13*q.endpoint := by
  have head := Nat.le_trans (gate_cost n answers r) price
  have tag := output_cost low width answers price o.tag.toList (by rw [Vector.length_toList]; omega)
  have arg := output_cost low width answers price o.index (by have := o.indexWidth; omega)
  have cnt := output_cost low width answers price o.count (by have := o.countWidth; omega)
  have packet := output_cost low width answers price (o.payload.flatMap Vector.toList)
    (by rw [Replay.flat_length]; have := o.capacity; omega)
  simp only [Round.size,compile,Vector.toList_map,flat_map]
  unfold operands at head
  omega

private theorem wire_eq (pins : List Nat) (r : Round) (pub : Bits) (i : Nat) :
    wire (gates pub (relocate pins 0 r.code)) (atGate pins r.code.length i) =
    wire (gates (Exact.tape pins pub) r.code) i := by
  have eq := Exact.run_eq pins 0 _ _ r.code (Exact.start pins pub) i
  rw [Nat.zero_add] at eq
  exact eq

private theorem read_eq (pins : List Nat) (r : Round) (pub : Bits) (is : List Nat) :
    readNat (gates pub (relocate pins 0 r.code)) (is.map (atGate pins r.code.length)) =
    readNat (gates (Exact.tape pins pub) r.code) is :=
  Exact.read_eq _ _ _ (wire_eq pins r pub) is

private theorem payload_eq (pins : List Nat) (r : Round) (pub : Bits) (o : Outputs q) :
    Oracle.payload (gates pub (o.compile r pins).code) (o.compile r pins) =
    Oracle.payload (gates (Exact.tape pins pub) r.code) (o.source r) := by
  simp only [Oracle.payload,Outputs.compile,Outputs.source,read_eq,← List.map_take,List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply,Vector.toList_map,read_eq]

/-- Left and right registers can come from different rounds and can
receive different suffixes. No query is made in either half. -/
@[expose] public def player (l r : Round) (x y : Outputs q) (p s : List Nat) : Oracle.Player :=
  ⟨[],⟨x.compile l p,y.compile r s⟩⟩

/-- Semantics on the source registers, before any translation. -/
@[expose] public def output (l r : Round) (x y : Outputs q) (a b : Bits) : Oracle.Move :=
  let left := gates a l.code
  let right := gates b r.code
  ⟨readNat left x.tag.toList,readNat left x.index,
    Oracle.payload left (x.source l),Oracle.payload right (y.source r)⟩

public theorem compiled_output (l r : Round) (x y : Outputs q) (p s : List Nat) (pub : Bits) :
    Oracle.eval (player l r x y p s).final pub =
      output l r x y (Exact.tape p pub) (Exact.tape s pub) := by
  simp only [player,Oracle.eval,output,payload_eq]
  simp only [Outputs.compile,Vector.toList_map,read_eq]

public theorem eligible (cost : Adequate d plan en q) {l r : Round}
    (left : l.size ≤ d.limits.work) (right : r.size ≤ d.limits.work)
    (x y : Outputs q) {m n : Nat} (wm : m ≤ q.endpoint) (wn : n ≤ q.endpoint)
    (a b : Bits) :
    Oracle.Eligible (q.limits d.limits.rounds)
      (player l r x y (historyPins m a) (historyPins n b)) := by
  have le : d.limits.work ≤ q.endpoint :=
    Nat.le_trans (by omega : d.limits.work ≤ d.limits.work + d.limits.rounds + 1) cost.size.network
  have low := Nat.le_trans cost.traffic le
  have first := x.affordable low wm a (Nat.le_trans left le)
  have second := y.affordable low wn b (Nat.le_trans right le)
  have paid := Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth))
    cost.simulation
  refine ⟨Nat.zero_le _,?_⟩
  change 0 + ((x.compile l (historyPins m a)).size +
    (y.compile r (historyPins n b)).size) ≤ q.work
  omega

end TlsAuthentication.Foundations.Signatures.Order.Registers
