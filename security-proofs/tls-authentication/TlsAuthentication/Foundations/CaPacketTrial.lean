module

public import TlsAuthentication.Foundations.CaPacketDisplacement
import all TlsAuthentication.Foundations.CaExactRegisters
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.ReplayCount

/-!
# Charging and reading a single variable-offset CA trial

A trial fixes the program, the history layout and the source wires.
The certificate offset is then determined by the actual evaluation
of that circuit. Its bits can depend on all of the enrollment input
visible to the original network program.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Lookup Extract Exact Spec.TlsConn

public structure Trial (l : Limits) where
  round : Round
  layout : List Nat
  window : List (Vector Nat 8)
  offset : Offset
  cost : round.size ≤ l.work

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {l : Limits}

/-- The trial may expose internal registers even when the emitted
packet uses a different encoding or a shorter output. -/
@[expose] public def Trial.select (t : Trial l) (input : Bits) : Bytes :=
  let past := tape t.layout input
  let reg := gates past t.round.code
  let body := t.window.map (Replay.byte reg)
  candidateAt (body.take 16384) (readNat reg t.offset.toList)

@[expose] public def Trial.pins (t : Trial l) (q : Resources) : List Nat :=
  t.layout.map fun i => if i < q.endpoint+2 then i else 0

private theorem bounded (t : Trial l) (q : Resources) : ∀ i ∈ t.pins q, i ≤ q.endpoint+2 := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  split <;> omega

public theorem Trial.visible (t : Trial l) (q : Resources) {input : Bits}
    (len : input.length ≤ q.endpoint) : tape (t.pins q) input = tape t.layout input := by
  rw [tape,pins,List.map_map,tape]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  split
  · rfl
  · rename_i h
    rw [show wire (false :: true :: input) i = false by
      rw [wire,List.getElem?_eq_none (by simp only [List.length_cons]; omega)]; rfl]
    rfl

@[expose] public def Trial.relocated (t : Trial l) (q : Resources) :=
  replay (t.pins q) {t.round with packet := t.window}

@[expose] public def Trial.selector (t : Trial l) (q : Resources) : Offset :=
  t.offset.map (atGate (t.pins q) t.round.code.length)

@[expose] public def Trial.player (t : Trial l) (q : Resources) :=
  (shifted (t.relocated q) (t.selector q)).player 0

private theorem code_length (t : Trial d.limits) (cost : Adequate d plan en q) :
    t.round.code.length ≤ q.endpoint := by
  have bound := t.cost
  have low := cost.size.network
  have operands := ReplayTable.operands t.round.code
  unfold Round.size at bound
  omega

private theorem register_le (t : Trial d.limits) (cost : Adequate d plan en q) (i : Nat) :
    atGate (t.pins q) t.round.code.length i ≤ q.endpoint + q.endpoint + 2 := by
  exact relocated_address (bounded t q) (code_length t cost) i

private theorem option_bound (t : Trial d.limits) (cost : Adequate d plan en q)
    (x : Option (Vector Nat 8)) (j : Nat) (hj : j < 8) :
    ((x.map (Vector.map (atGate (t.pins q) t.round.code.length))).getD
      (Vector.replicate 8 0))[j] ≤ q.endpoint + q.endpoint + 2 := by
  cases x with
  | none => simp only [Option.map_none,Option.getD_none,Vector.getElem_replicate]; omega
  | some v =>
    simp only [Option.map_some,Option.getD_some,Vector.getElem_map]
    exact register_le t cost _

public theorem Trial.eligible (t : Trial d.limits) (cost : Adequate d plan en q) :
    Oracle.Eligible (q.limits 0) (t.player q) := by
  have floor := cost.traffic
  have bound := cost.size.network
  have total := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ cost.depth)) cost.simulation
  have enough : 65*q.endpoint ≤ q.work := by omega
  apply Replay.eligible_of_size
  refine Nat.le_trans (projected_cost (n := q.endpoint) (by omega) _ _ ?_ ?_ ?_ ?_)
    (Nat.le_trans (by omega) enough)
  · rw [relocated,replay,length_relocate]
    exact code_length t cost
  · have paid := gate_price (by omega) (bounded t q) t.round (Nat.le_trans t.cost (by omega))
    exact Nat.le_trans paid (by omega)
  · intro i
    unfold source
    simp only [relocated,replay,List.getElem?_map]
    exact option_bound t cost (t.window[i/8]?) _ (Nat.mod_lt _ (by decide))
  · intro i mem
    rw [selector,Vector.toList_map] at mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    exact register_le t cost _

private theorem selector_eq (t : Trial l) (q : Resources) (input : Bits) :
    distance (t.relocated q) (t.selector q) input =
      readNat (gates (tape (t.pins q) input) t.round.code) t.offset.toList := by
  simp only [distance,Trial.relocated,replay,Trial.selector,Vector.toList_map]
  apply Exact.read_eq
  intro i
  have same := Exact.run_eq (t.pins q) 0 _ _ t.round.code (Exact.start _ input) i
  rw [Nat.zero_add] at same
  exact same

public theorem Trial.run (t : Trial l) (q : Resources) (input : Bits)
    (fits : input.length ≤ q.endpoint) (valid : t.select input ≠ []) :
    (Oracle.run (t.player q) input (fun _ _ => ((), [])) ()).2.left = t.select input := by
  have eq : candidateAt (((t.relocated q).bytes input).take 16384)
      (distance (t.relocated q) (t.selector q) input) = t.select input := by
    rw [selector_eq,relocated,replay_bytes,t.visible q fits]
    rfl
  exact (answer _ _ _ (by rw [eq]; exact valid)).trans eq

end TlsAuthentication.Foundations.Authority.Packet
