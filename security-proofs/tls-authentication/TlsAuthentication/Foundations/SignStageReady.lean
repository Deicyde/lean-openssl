module

public import TlsAuthentication.Foundations.SignStagePins
public import TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignOnlineFeed
import all TlsAuthentication.Foundations.SignaturePayload
import all TlsAuthentication.Foundations.GeneratorProbe
import all tls.Wire.Presentation
import all TlsAuthentication.Foundations.SignStagePins
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.CaGateCharge
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.LookupGates
import all TlsAuthentication.Targets.Adversary

/-!
# A priced shared prefix for the reached network round

Push the presence bit past the new gates. Each pin address can be
clipped to the given bound, leaving the shared prefix untouched.
The bound can scale with the number of previous oracle replies.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Packet.Fragments (fee)
open Authority.Machine (gate_count_fee)

variable {A : Type} {src : A → Bits} {past : A → Option Bits} {r : Round}
  {n bound depth : Nat}

public theorem pin_ready_bound (low : 2^24 ≤ n)
    (width : ∀ u, (src u).length + n ≤ bound) (base : Code)
    (paid : fee base + 2 * (gatesFor depth * (accesses r).length) * (natBits bound).length ≤ n/8)
    (on : ∃ j, ∀ u, wire (gates (src u) base) j = (past u).isSome)
    (hit : ∀ j ∈ accesses r, BitsTest.Reads (fun u => gates (src u) base)
      (fun u => wire ((past u).getD []) j) depth (fun u => (past u).isSome)) :
    ∃ (first : Code) (pins : List Nat), fee first ≤ n/8 ∧ (∀ k ∈ pins, k ≤ bound) ∧
      (∃ j, ∀ u, wire (gates (src u) first) j = (past u).isSome) ∧
      ∀ u bs, past u = some bs → ∀ j ∈ accesses r,
        wire (pins.map (wire (gates (src u) first))) j = wire bs j := by
  have space (u : A) :
      (src u).length + 2 + base.length + gatesFor depth * (accesses r).length ≤ bound := by
    have price : 1 ≤ (natBits bound).length := by
      simp only [natBits,List.length_append,List.length_cons]
      omega
    have count := Nat.le_mul_of_pos_right (2 * (gatesFor depth * (accesses r).length)) price
    have := gate_count_fee base
    have := width u
    omega
  obtain ⟨rest,pins,_,cost,small,values⟩ := pin_decisions base space hit
  refine ⟨base ++ rest,pins,?_,small,?_,values⟩
  · rw [Authority.Packet.Fragments.fee_append]
    exact Nat.le_trans (Nat.add_le_add_left cost _) paid
  obtain ⟨j,yes⟩ := on
  refine ⟨rest.length+j,fun u => ?_⟩
  change wire (Authority.Lookup.run (false :: true :: src u) (base ++ rest)) _ = _
  rw [run_append]
  exact (wire_after _ _ _).trans (yes u)

public theorem pin_direct_bound (low : 2^24 ≤ n)
    (width : ∀ u, (src u).length + n ≤ bound) (base : Code)
    (paid : fee base ≤ n/8)
    (on : ∃ j, ∀ u, wire (gates (src u) base) j = (past u).isSome)
    (hit : ∀ j ∈ accesses r, ∃ k, ∀ u bs, past u = some bs →
      wire (gates (src u) base) k = wire bs j) :
    ∃ (first : Code) (pins : List Nat), fee first ≤ n/8 ∧ (∀ k ∈ pins, k ≤ bound) ∧
      (∃ j, ∀ u, wire (gates (src u) first) j = (past u).isSome) ∧
      ∀ u bs, past u = some bs → ∀ j ∈ accesses r,
        wire (pins.map (wire (gates (src u) first))) j = wire bs j := by
  have clipped (j : Nat) (hj : j ∈ accesses r) :
      ∃ k, k ≤ bound ∧ ∀ u bs, past u = some bs → wire (gates (src u) base) k = wire bs j := by
    obtain ⟨k,value⟩ := hit j hj
    refine ⟨min bound k,Nat.min_le_left _ _,fun u bs hu => ?_⟩
    have room : (gates (src u) base).length ≤ bound := by
      rw [produced]
      have := gate_count_fee base
      have := width u
      omega
    exact (BitsTest.safe room k).trans (value u bs hu)
  obtain ⟨pins,small,values⟩ := pin_list (src := fun u => gates (src u) base) (past := past)
    (r := r) clipped
  exact ⟨base,pins,paid,small,on,values⟩

public theorem pin_ready (low : 2^24 ≤ n)
    (width : ∀ u, (src u).length ≤ 5*n) (base : Code)
    (paid : fee base + 2 * (gatesFor depth * (accesses r).length) * (natBits (6*n)).length ≤ n/8)
    (on : ∃ j, ∀ u, wire (gates (src u) base) j = (past u).isSome)
    (hit : ∀ j ∈ accesses r, BitsTest.Reads (fun u => gates (src u) base)
      (fun u => wire ((past u).getD []) j) depth (fun u => (past u).isSome)) :
    ∃ (first : Code) (pins : List Nat), fee first ≤ n/8 ∧ (∀ k ∈ pins, k ≤ 6*n) ∧
      (∃ j, ∀ u, wire (gates (src u) first) j = (past u).isSome) ∧
      ∀ u bs, past u = some bs → ∀ j ∈ accesses r,
        wire (pins.map (wire (gates (src u) first))) j = wire bs j := by
  exact pin_ready_bound low (fun u => by have := width u; omega) base paid on hit

public theorem pin_direct (low : 2^24 ≤ n)
    (width : ∀ u, (src u).length ≤ 5*n) (base : Code)
    (paid : fee base ≤ n/8)
    (on : ∃ j, ∀ u, wire (gates (src u) base) j = (past u).isSome)
    (hit : ∀ j ∈ accesses r, ∃ k, ∀ u bs, past u = some bs →
      wire (gates (src u) base) k = wire bs j) :
    ∃ (first : Code) (pins : List Nat), fee first ≤ n/8 ∧ (∀ k ∈ pins, k ≤ 6*n) ∧
      (∃ j, ∀ u, wire (gates (src u) first) j = (past u).isSome) ∧
      ∀ u bs, past u = some bs → ∀ j ∈ accesses r,
        wire (pins.map (wire (gates (src u) first))) j = wire bs j := by
  exact pin_direct_bound low (fun u => by have := width u; omega) base paid on hit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}

open Online (Supported live)
open Experiment Spec.TlsConn

private def quota (size pub : Nat) := max (size - pub) (size / 2)

/-- A credential reply and the initial public input have already been
charged together. All other replies fit in half the endpoint budget. -/
private theorem quota_paid (env : Conditional.Environment d plan en q) {ω : Ω}
    (hw : d.law.support ω) {x : Observation} {i j : Nat} {m : Oracle.Move} {bs : Bits}
    {coins : Nat → Bytes}
    (ok : Answer d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
      coins plan.slots i m j bs) :
    bs.length ≤ quota q.endpoint (initialBits (d.publicInput ω)).length := by
  have low := env.cost.traffic
  have high := env.cost.size.network
  unfold quota
  cases ok with
  | idle => simp only [List.length_cons,List.length_nil]; omega
  | failed => simp only [List.length_cons,List.length_nil]; omega
  | reveal g sk lookup cred =>
    let encode := fun entry : Grant => match d.server.credential (d.initial ω) entry.key with
      | none => [false]
      | some secret => true :: octets secret
    have part := Online.field encode g _ (List.mem_of_getElem? lookup)
    have eq : encode g = true :: octets sk := by simp [encode,cred]
    rw [eq] at part
    have whole := env.cost.size.material ω hw
    change (initialBits (d.publicInput ω) ++ _ ++
      vectorBits encode (d.publicInput ω).directory).length +
      (serviceTape d plan ω).length ≤ q.endpoint at whole
    rw [List.length_append,List.length_append] at whole
    omega
  | sign g op lookup key alg input logged =>
    obtain ⟨_,_,_,signed,_⟩ := Origins.signed_origin env.server a hw x logged
    obtain ⟨cv,_,_,eq⟩ := signed.output
    rw [eq]
    have size := Signatures.signature_length cv
    have head := Generator.Probe.header_bound cv.signature.items.length
    simp only [List.length_cons,octets,vectorBits,List.length_append,Generator.Probe.raw_length]
    omega

private theorem reply_width (env : Conditional.Environment d plan en q)
    {ω : Ω} (hw : d.law.support ω) {x : Observation} {i : Nat} {rs : List Row}
    {coins : Nat → Bytes}
    (ok : ValidRows d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
      coins plan.slots i rs) (k : Nat) :
    (replies rs k).length ≤ min k rs.length * quota q.endpoint (initialBits (d.publicInput ω)).length := by
  induction ok generalizing k with
  | nil => simp [replies]
  | cons ans _ ih =>
    cases k with
    | zero => simp [replies]
    | succ k =>
      have next (v : Nat) : min (k+1) (v+1) = min k v + 1 := by omega
      simp only [replies,List.take_succ_cons,List.flatMap_cons,List.length_append,
        List.length_cons,next,Nat.succ_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add (ih k) (quota_paid env hw ans)

private theorem live_cost (env : Conditional.Environment d plan en q) (i : Nat)
    (u : Supported d plan q a z) :
    let pub := (initialBits (d.publicInput u.val)).length
    (live i u).length ≤ pub + min i a.val.length * quota q.endpoint pub := by
  dsimp only
  obtain ⟨w,hw,hit⟩ := u
  have good := hit
  obtain ⟨fixed,_,x,done,yes,_⟩ := hit
  rw [live,Synthesis.tape_eq i good done]
  have rows := actual_valid env hw fixed done yes
  have paid := reply_width env hw (pad rows (a.val.length - (actualRows d plan a w x).length)) i
  change (replies (calls d plan a w x) i).length ≤ min i (calls d plan a w x).length *
    quota q.endpoint (initialBits (d.publicInput w)).length at paid
  rw [calls_length] at paid
  rw [feed,List.length_append]
  exact Nat.add_le_add_left paid _

public theorem live_width (env : Conditional.Environment d plan en q) (i : Nat)
    (u : Supported d plan q a z) :
    (live i u).length ≤ (min i a.val.length + 1) * q.endpoint := by
  apply Nat.le_trans (live_cost env i u)
  rw [Nat.succ_mul,Nat.add_comm _ q.endpoint]
  exact Nat.add_le_add (Registers.input_size env.cost u.property.1)
    (Nat.mul_le_mul_left _ (by unfold quota; omega))

public theorem live_budget (env : Conditional.Environment d plan en q) (i : Nat)
    (u : Supported d plan q a z) {slots : Nat} (many : 2 ≤ slots)
    (size : min i a.val.length ≤ slots) : (live i u).length ≤ slots * q.endpoint := by
  apply Nat.le_trans (live_cost env i u)
  let pub := (initialBits (d.publicInput u.val)).length
  have small : pub ≤ q.endpoint := Registers.input_size env.cost u.property.1
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (quota q.endpoint pub) size) pub)
  have first : pub + 2 * quota q.endpoint pub ≤ 2 * q.endpoint := by unfold quota; omega
  have later := Nat.mul_le_mul_left (slots-2) (show quota q.endpoint pub ≤ q.endpoint by unfold quota; omega)
  have eq : slots = 2 + (slots - 2) := by omega
  rw [eq,Nat.add_mul,Nat.add_mul]
  omega

public theorem live_width_64 (env : Conditional.Environment d plan en q)
    (rounds : d.limits.rounds ≤ 64) (i : Nat) (u : Supported d plan q a z) :
    (live i u).length ≤ 65 * q.endpoint := by
  apply Nat.le_trans (live_width env i u)
  apply Nat.mul_le_mul_right
  have := a.property.1
  omega

public theorem live_query_width_64 (env : Conditional.Environment d plan en q)
    (rounds : d.limits.rounds ≤ 64) {i : Nat} (hi : i < a.val.length)
    (u : Supported d plan q a z) : (live i u).length ≤ 64 * q.endpoint := by
  apply Nat.le_trans (live_width env i u)
  apply Nat.mul_le_mul_right
  have := a.property.1
  omega

public theorem live_all_width_64 (env : Conditional.Environment d plan en q)
    (rounds : d.limits.rounds ≤ 64) (i : Nat) (u : Supported d plan q a z) :
    (live i u).length ≤ 64 * q.endpoint := by
  have := a.property.1
  exact live_budget env i u (by decide) (by omega)

public theorem live_query_width_63 (env : Conditional.Environment d plan en q)
    (rounds : d.limits.rounds ≤ 64) {i : Nat} (hi : i < a.val.length)
    (u : Supported d plan q a z) : (live i u).length ≤ 63 * q.endpoint := by
  have := a.property.1
  exact live_budget env i u (by decide) (by omega)

end TlsAuthentication.Foundations.Signatures.Order.Observed
