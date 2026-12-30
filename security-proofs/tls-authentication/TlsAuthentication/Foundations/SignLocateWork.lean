module

public import TlsAuthentication.Foundations.SignLocateDER
public import TlsAuthentication.Foundations.SignLocateAlias
public import TlsAuthentication.Foundations.SignLocatePlayer
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # The remaining computation after recovering the protected handshake bytes -/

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

/-- Signature extraction, width and tag are built by the reader.
Only the index and the actual transcript digest need extra gates. -/
@[expose] public def Finish (row : A → Supported d plan q a z) (first : Code) :=
  ∃ (extra : Code) (idx : A → Nat), fee extra ≤ 997*2^40 ∧
    Resolves (publicAt row) q (needed a.val.length ∘ row) idx ∧
    Simple (fun u => gates (live a.val.length (row u)) (first ++ extra))
      (remainingFields row idx) 29

@[expose] public def DataReady (row : A → Supported d plan q a z) (src : A → Bits) :=
  Located row src ∧ CertificateView row src ∧ LeafView row src

@[expose] public def Decode (row : A → Supported d plan q a z) :=
  ∃ first : Code, fee first ≤ 677*2^40 ∧
    Material row (fun u => gates (live a.val.length (row u)) first) ∧
    ∀ rest : Code, fee (first ++ rest) ≤ 708*2^40 →
      DataReady row (fun u => gates (live a.val.length (row u)) (first ++ rest)) →
      Finish row (first ++ rest)

public theorem Decode.recovered {rows : A → Supported d plan Calibration.resources a z}
    (env : Conditional.Environment d plan en Calibration.resources)
    (build : Decode rows) : Recovered rows := by
  obtain ⟨first,paid,mat,assemble⟩ := build
  refine ⟨first,paid,mat,?_⟩
  intro rest price seen
  obtain ⟨code,cost,cert⟩ := exposed_certificate (input := live a.val.length ∘ rows)
    (fun u => live_size env _ (rows u)) price seen
  have haveData : DataReady rows
      (fun u => gates (live a.val.length (rows u)) (first ++ rest ++ code)) :=
    ⟨seen.keep code,cert,cert.leaf_wires⟩
  have cheap : fee (first ++ rest ++ code) ≤ 708*2^40 := by
    rw [Authority.Packet.Fragments.fee_append]
    omega
  rw [List.append_assoc] at haveData cheap
  obtain ⟨extra,idx,room,key,done⟩ := assemble _ cheap haveData
  refine ⟨code ++ extra,idx,?_,key,?_⟩
  · rw [Authority.Packet.Fragments.fee_append]
    omega
  simp only [List.append_assoc] at done ⊢
  exact done

public theorem finish_public (env : Conditional.Environment d plan en q)
    (cheap : fee tail ≤ 997*2^40)
    (slot : Simple (fun u => gates (live a.val.length (row u)) (base ++ tail))
      (digits (q.endpoint.log2+1) (publicSlot ∘ row)) 29)
    (hash : Simple (fun u => gates (live a.val.length (row u)) (base ++ tail))
      (hashFields row) 29) :
    Finish row base := by
  refine ⟨tail,_,cheap,public_resolves env,?_⟩
  intro bit mem
  rcases List.mem_append.mp mem with a | b
  · exact slot bit a
  exact hash bit b

public theorem finish_unique (env : Conditional.Environment d plan en q)
    {ω : Ω} {c : Nat} (hw : d.law.support ω)
    (unique : ∀ g ∈ (d.publicInput ω).directory, Source.activeAt (d.publicInput ω) g →
      g.certificateIndex = c)
    (cheap : fee tail ≤ 997*2^40)
    (hash : Simple (fun u => gates (live a.val.length (row u)) (base ++ tail))
      (hashFields row) 29) : Finish row base := by
  obtain ⟨idx,key,bits⟩ := single_alias env hw unique hash
  exact ⟨tail,idx,cheap,key,bits⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
