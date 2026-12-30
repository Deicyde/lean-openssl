module

public import TlsAuthentication.Foundations.SignLocateReduction
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # Reading the answer at any endpoint scale -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

open Authority.Packet.Fragments (fee)
open Observed (Measured MeasuredHead columns restrict Resolves publicAt Priced Asked Answered)

open Observed (questionBill answerBill)
open Targets.Recorder

@[expose] public def readerGates := 11000000000 + (1000 + 26*(48*2^26))
@[expose] public def readerFee (n : Nat) := 2 * readerGates * (4*n.log2+13)

public theorem reader_calibration : readerFee (2^40) ≤ 31*2^40 := by decide +kernel

public theorem read_all (env : Conditional.Environment d plan en q)
    (mat : Material row (fun u => gates (input u) base)) :
    ∃ tail : Code, tail.length ≤ readerGates ∧
      DataReady row (fun u => gates (input u) (base ++ tail)) := by
  obtain ⟨start,n,seen⟩ := locate_result env mat
  obtain ⟨shift,m,cert⟩ := align_certificate seen
  refine ⟨start ++ shift,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add n m
  rw [← List.append_assoc]
  exact ⟨seen.keep shift,cert,cert.leaf_wires⟩

public theorem read_priced (env : Conditional.Environment d plan en q)
    (small : fee base ≤ q.endpoint*q.endpoint)
    (mat : Material row (fun u => gates (live a.val.length (row u)) base)) :
    ∃ rest : Code, fee rest ≤ readerFee q.endpoint ∧
      DataReady row (fun u => gates (live a.val.length (row u)) (base ++ rest)) := by
  obtain ⟨tail,len,out⟩ := read_all (input := live a.val.length ∘ row) env mat
  have low : 2^24 ≤ q.endpoint := by
    have := env.cost.traffic
    have := env.cost.size.network
    omega
  have room : base.length + tail.length ≤ q.endpoint*q.endpoint := by
    have scale := Nat.mul_le_mul low low
    have := Authority.Machine.gate_count_fee base
    unfold readerGates at len
    omega
  obtain ⟨rest,_,paid,same⟩ := clean_append (input := live a.val.length ∘ row)
    low (fun u => live_size env _ (row u)) room
  refine ⟨rest,Nat.le_trans paid (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ len)),?_⟩
  exact (congrArg (DataReady row) (funext same)).mpr out

/-- For each candidate circuit, the added fee is determined before
seeing a sample. The postprocessing can use all recovered fields. -/
@[expose] public def PacketWork (row : A → Supported d plan q a z) (price : Nat) :=
  ∃ first : Code, fee first + readerFee q.endpoint ≤ price ∧
    Material row (fun u => gates (live a.val.length (row u)) first) ∧
    ∀ rest : Code, fee rest ≤ readerFee q.endpoint →
      DataReady row (fun u => gates (live a.val.length (row u)) (first ++ rest)) →
      ∃ (extra : Code) (idx : A → Nat), fee first + readerFee q.endpoint + fee extra ≤ price ∧
        Resolves (publicAt row) q (needed a.val.length ∘ row) idx ∧
        Simple (fun u => gates (live a.val.length (row u)) (first ++ rest ++ extra))
          (remainingFields row idx) 29

public theorem packet_answer (env : Conditional.Environment d plan en q) {price : Nat}
    (room : price + gatesFor 29 * Observed.count q.endpoint ≤ q.endpoint*q.endpoint)
    (back : price + gatesFor 29 * (16 + 8 * 2048) ≤ q.endpoint*q.endpoint)
    (work : PacketWork row price) : Answered row (answerBill q.endpoint 29 price) := by
  obtain ⟨start,cost,mat,finalize⟩ := work
  have small := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) cost)
    (Nat.le_trans (Nat.le_add_right _ _) room)
  obtain ⟨rest,paid,ready⟩ := read_priced env (base := start) small mat
  obtain ⟨extra,idx,bill,key,cols⟩ := finalize rest paid ready
  refine answer_at env room back ?_ (ready.1.keep extra) key cols
  rw [Authority.Packet.Fragments.fee_append,Authority.Packet.Fragments.fee_append]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left paid _) _) bill

/-- The original residual for arbitrary resources. Every query can be
charged separately and the receipt for the final answer includes the
stream reader. The cost requirements are explicit proof goals. -/
public theorem packet_residual (env : Conditional.Environment d plan en q) {ε : Rat}
    (build : 0 < ε → ε < 1 → ∀ (a : d.Attacker) (z : Advice d),
      q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length →
      ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit →
      Observed.Hard (id : Supported d plan q a z → _) →
      ∃ (query : Round → Nat) (price : Nat),
        (a.val.map query).sum + answerBill q.endpoint 29 price ≤ q.work ∧
        price + gatesFor 29 * Observed.count q.endpoint ≤ q.endpoint*q.endpoint ∧
        price + gatesFor 29 * (16 + 8 * 2048) ≤ q.endpoint*q.endpoint ∧
        (∀ i r, a.val[i]? = some r → Asked (id : Supported d plan q a z → _) i (query r)) ∧
        PacketWork (id : Supported d plan q a z → _) price) :
    Residual d plan en q (instrument actual) ε := by
  intro pos small a z cost mass
  by_cases hard : Observed.Hard (id : Supported d plan q a z → _)
  · obtain ⟨_,_,bill,room,back,asks,out⟩ := build pos small a z cost mass hard
    exact Observed.stage_covers env bill asks (packet_answer env room back out)
  apply Classical.byContradiction
  intro fail
  exact hard fun _ _ cap => Classical.byContradiction fun easy =>
    fail (Observed.covers env cap easy)

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
