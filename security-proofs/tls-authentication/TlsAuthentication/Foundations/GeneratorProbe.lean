module

public import TlsAuthentication.Foundations.GeneratorProbeWire
public import TlsAuthentication.Foundations.Resources
import all tls.Connection.State
import all tls.Random
import all HostComp

/-!
# Semantics and cost of a fixed one-bit generator test

The player uses the same route and readout address on every sample.
The correctness theorem is conditional on reaching this route with the
specified input width. The player fits the existing generator limits.
-/

namespace TlsAuthentication.Foundations.Generator.Probe
open Targets Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {rng next : Rng} {bs tape : Bytes}
  {k width i : Nat} {counts : Spec.HostOp → Nat}

public theorem test_iff
    (setup : (Rng.setup ⟨d.address, (d.publicInput ω).epoch⟩ (d.publicInput ω).cfg).run.run
      (d.host ω 0) = .done rng)
    (positive : 0 < k) (within : k ≤ d.limits.rounds)
    (draw : (rng.draw ⟨d.address, (d.publicInput ω).epoch⟩ .publicDrbg 32).run.runFrom
      (d.host ω k) (fun _ => 0) = (some (bs, next), counts))
    (fits : counts .randomByte ≤ d.limits.bytesPerPart) (long : 32 ≤ tape.length)
    (len : bs.length = 32) (size : (aux d plan en ω).length = width)
    (inside : i < 256) (replace : Bool) :
    Test d plan en ω (player k width i) replace tape ↔
      bit (if replace then tape.take 32 else bs) i = true := by
  simp only [Test, setup]
  apply guess_reply (input := aux d plan en ω) _ _ size inside
  · exact first_reply positive within draw fits long replace
  · split
    · exact List.length_take_of_le long
    · exact len

private theorem raw_length (bs : Bytes) :
    (bs.flatMap (fun b => (List.range 8).map b.toNat.testBit)).length = 8*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      ih, List.length_cons]
    omega

private theorem header_bound (n : Nat) : (natBits n).length ≤ 2*n + 3 := by
  have := Nat.log2_le_self n
  simp only [natBits, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_map, List.length_range]
  omega

public theorem width_bound (cost : Adequate d plan en q) (hw : d.law.support ω) :
    (aux d plan en ω).length ≤ 10*q.endpoint + 3 := by
  have h := cost.size.material ω hw
  have head := header_bound (serviceTape d plan ω).length
  simp only [aux, octets, vectorBits, List.length_append, raw_length]
  omega

private theorem readout_size (width i : Nat) :
    (readout width i).size = (natBits (address width i)).length + 49 := by
  have tag : indicesSize (#v[address width i, 0, 0] : Vector Nat 3).toList =
      5 + ((natBits (address width i)).length + (3 + (3 + 0))) := by
    change indicesSize [address width i, 0, 0] = _
    have header : (natBits 3).length = 5 := by decide +kernel
    have emptyBit : (natBits 0).length = 3 := by decide +kernel
    simp only [indicesSize, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, emptyBit]
    exact congrArg (fun x => x + ((natBits (address width i)).length + (3 + (3 + 0)))) header
  have zero : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := rfl
  have empty : indicesSize [] = 3 := rfl
  simp only [readout, Oracle.Instruction.size, Circuit.Round.size, List.flatMap_nil, tag,
    zero, empty]
  omega

/-- Explicit charges include the initial request, its 32 payload bytes,
the address of the inspected wire and the entire final instruction. -/
public theorem cost_bound (k width : Nat) (inside : i < 256) :
    ((player k width i).queries.map Oracle.Instruction.size).sum +
      (player k width i).final.size ≤ 5*k + 2*width + 1800 := by
  have first := Oracle.CopyMove.size_le k (request k)
  change (Oracle.CopyMove.instruction k (request k)).size ≤ 5*k + 31*(32+0) + 148 at first
  have last := header_bound (address width i)
  have atWire : address width i = 2 + width + 1 + 13 + i := rfl
  rw [atWire] at last
  simp only [player, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readout_size, atWire]
  omega

public theorem eligible (cost : Adequate d plan en q) (within : k ≤ d.limits.rounds)
    (size : width ≤ 10*q.endpoint + 3) (inside : i < 256) :
    Oracle.Eligible q.generator (player k width i) := by
  constructor
  · change 1 ≤ q.draws
    have := cost.draws
    omega
  · refine Nat.le_trans (cost_bound k width inside) ?_
    change 5*k + 2*width + 1800 ≤ q.work
    have floor := cost.traffic
    have network := cost.size.network
    have paid : q.endpoint * 65 ≤ q.work :=
      Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth))
        cost.simulation
    omega

end TlsAuthentication.Foundations.Generator.Probe
