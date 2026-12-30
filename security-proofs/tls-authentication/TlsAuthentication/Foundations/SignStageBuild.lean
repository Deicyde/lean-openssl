module

public import TlsAuthentication.Foundations.SignStageMove
public import TlsAuthentication.Foundations.SignStageReady
public import TlsAuthentication.Foundations.SignStageFee
public import TlsAuthentication.Foundations.SignStageSquare
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Charging network replay and any following service gates -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (stack roundCode)
open Authority.Exact (atGate)
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

variable {r : Round} {src : A → Bits} {past : A → Option Bits} {first extra : Code}

open Authority.Machine (gate_fee_le roundCode_size)

public theorem round_room (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) : r.size ≤ q.endpoint :=
  (Online.price_of_network env.cost a).1 r (List.mem_of_getElem? round)

/-- The remaining capacity can hold additional gates for a server call.
The first round consumes no space for preparation of the input. -/
@[expose] public def Stage (row : A → Supported d plan q a z) (i : Nat)
    (r : Round) (code : Code) :=
  fee code ≤ stageBase q.endpoint r ∧
  FrameWires (fun u => gates (live i (row u)) code) (presentAt i ∘ row) r

public theorem first_stage (env : Conditional.Environment d plan en q)
    (round : a.val[0]? = some r) : Stage row 0 r r.code := by
  refine ⟨?_,frame_first env round⟩
  have size : fee r.code ≤ r.size := Nat.le_trans (gate_fee_le (roundCode r)) (roundCode_size r)
  unfold stageBase
  omega

public theorem extend_stage (ready : Stage row i r first)
    (paid : fee first + fee extra ≤ stageBase q.endpoint r) :
    Stage row i r (first ++ extra) :=
  ⟨by rwa [Authority.Packet.Fragments.fee_append],frame_suffix (src := live i ∘ row) ready.2 _⟩

public theorem ask_stage (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (round : a.val[i]? = some r) (ready : Stage row i r first)
    (service : ServiceBits codes row i r first) : Asked row i (stageBill q.endpoint r) :=
  stage_ask env (stage_room env (round_room env round)) (List.getElem?_eq_some_iff.mp round).choose
    (move_head env ex routes round ready.1 ready.2 service)

public theorem quiet_ask (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (ready : Stage row i r first)
    (quiet : QuietServer row i r) : Asked row i (stageBill q.endpoint r) := by
  obtain ⟨_,_,ex,routes⟩ := routes_exist env
  exact ask_stage env ex routes round ready (quiet_bits env ex routes round quiet _)

public theorem first_quiet (env : Conditional.Environment d plan en q)
    (round : a.val[0]? = some r) (quiet : QuietServer row 0 r) :
    Asked row 0 (stageBill q.endpoint r) :=
  quiet_ask env round (first_stage env round) quiet

/-- Neither branch selection nor a disclosure uses the packet outputs. -/
@[expose] public def controlOnly (r : Round) : Round := {r with count := [], packet := []}

@[expose] public def inputPins (r : Round) := accesses (controlOnly r)

variable {pins : List Nat}

public theorem stacked_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (paid : fee first ≤ q.endpoint/8)
    (bound : ∀ k ∈ pins, k ≤ q.endpoint*q.endpoint + q.endpoint)
    (yes : ∃ j, ∀ u, wire (gates (live i (row u)) first) j = (presentAt i (row u)).isSome)
    (hit : ∀ u bs, presentAt i (row u) = some bs → ∀ j ∈ inputPins r,
      wire (pins.map (wire (gates (live i (row u)) first))) j = wire bs j) :
    Stage row i r (stack first (roundCode r) pins).gates := by
  refine ⟨?_,frame_stack (r := controlOnly r) (src := live i ∘ row) yes hit⟩
  have price := roundCode_size r
  have count := gate_count_fee first
  have charge := stage_fee_square (low env.cost) (Nat.le_trans price (round_room env round))
    (earlier := first) (by omega) bound
  have le := gate_fee_le (roundCode r)
  unfold stageBase
  omega


public theorem direct_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (paid : fee first ≤ q.endpoint/8)
    (yes : ∃ j, ∀ u, wire (gates (live i (row u)) first) j = (presentAt i (row u)).isSome)
    (hit : ∀ j ∈ inputPins r, ∃ k, ∀ u bs, presentAt i (row u) = some bs →
      wire (gates (live i (row u)) first) k = wire bs j) :
    ∃ code, Stage row i r code := by
  obtain ⟨_,_,small,bound,on,pins⟩ := pin_direct_bound (r := controlOnly r) (src := live i ∘ row)
    (past := presentAt i ∘ row) (low env.cost)
    (fun u => Nat.add_le_add_right (Online.live_size env i (row u)) q.endpoint)
    first paid yes hit
  exact ⟨_,stacked_stage env round small bound on pins⟩

public theorem sparse_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r)
    (paid : fee first + 2 * (gatesFor depth * (inputPins r).length) *
      (natBits (q.endpoint*q.endpoint+q.endpoint)).length ≤ q.endpoint/8)
    (yes : ∃ j, ∀ u, wire (gates (live i (row u)) first) j = (presentAt i (row u)).isSome)
    (hit : ∀ j ∈ inputPins r, BitsTest.Reads (fun u => gates (live i (row u)) first)
      (fun u => wire ((presentAt i (row u)).getD []) j) depth
      (fun u => (presentAt i (row u)).isSome)) :
    ∃ code, Stage row i r code := by
  obtain ⟨_,_,small,bound,on,pins⟩ := pin_ready_bound (r := controlOnly r) (src := live i ∘ row)
    (past := presentAt i ∘ row) (low env.cost)
    (fun u => Nat.add_le_add_right (Online.live_size env i (row u)) q.endpoint)
    first paid yes hit
  exact ⟨_,stacked_stage env round small bound on pins⟩

/-- Shorter histories leave one extra round's worth of gates for the service. -/
public theorem short_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (paid : fee first ≤ q.endpoint/8)
    (bound : ∀ k ∈ pins, k ≤ 128*q.endpoint)
    (yes : ∃ j, ∀ u, wire (gates (live i (row u)) first) j = (presentAt i (row u)).isSome)
    (hit : ∀ u bs, presentAt i (row u) = some bs → ∀ j ∈ inputPins r,
      wire (pins.map (wire (gates (live i (row u)) first))) j = wire bs j)
    (free : fee extra ≤ r.size) :
    Stage row i r ((stack first (roundCode r) pins).gates ++ extra) := by
  have price := roundCode_size r
  have count := gate_count_fee first
  have charge := stage_fee (low env.cost) (Nat.le_trans price (round_room env round))
    (earlier := first) (by omega) bound
  have le := gate_fee_le (roundCode r)
  refine ⟨?_,frame_suffix (src := live i ∘ row) (frame_stack (r := controlOnly r) yes hit) _⟩
  rw [Authority.Packet.Fragments.fee_append]
  unfold stageBase
  omega

end TlsAuthentication.Foundations.Signatures.Order.Observed
