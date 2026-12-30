module

public import TlsAuthentication.Foundations.SignLocateResult
public import TlsAuthentication.Foundations.SignLocateDigest
public import TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # Three terminal fields determined by the recovered flight -/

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

/-- The client's actual transcript includes the retry transform and
the actual choice of whether to include the final ServerHello. -/
@[expose] public noncomputable def transcriptDigest (v : Supported d plan q a z) :=
  wireDigestAt (stream v) (isWide v) ((raw v).take (offset v))

@[expose] public noncomputable def hashFields (row : A → Supported d plan q a z) :=
  (List.range 48).flatMap fun j =>
    (List.range 8).map (BitsTest.octet (transcriptDigest ∘ row) j)

public theorem digest_fields (env : Conditional.Environment d plan en q)
    (read : Simple src (hashFields row) depth) :
    Simple src (digest (needed a.val.length ∘ row)) depth := by
  intro bit mem
  obtain ⟨j,hj,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp entry
  have h := read _ (List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨k,hk,rfl⟩⟩)
  refine ServiceRun.reuse h ?_
  intro u check
  have hsh : transcriptDigest (row u) =
      (needed a.val.length (row u)).left.drop 98 := (digest_at env (row u)).symm
  simp only [BitsTest.octet,Function.comp_apply] at check
  simp only [BitsTest.octet,hsh,List.length_drop,List.getElem?_drop,Function.comp_apply]
  exact ⟨by omega,trivial⟩

/-- No output byte of CertificateVerify, length bit, signature algorithm
or digest width occurs in these remaining columns. -/
@[expose] public noncomputable def remainingFields (row : A → Supported d plan q a z)
    (idx : A → Nat) :=
  digits (q.endpoint.log2+1) idx ++ hashFields row

public theorem terminal_columns (env : Conditional.Environment d plan en q)
    (h : Located row src) (read : Simple src (remainingFields row f) 29) :
    Simple src (columns q (needed a.val.length ∘ row) f) 29 ∧
    Simple src (right 2048 (needed a.val.length ∘ row)) 29 := by
  obtain ⟨tag,wide,body⟩ := h.read env
  refine ⟨?_,body⟩
  have dgs := digest_fields (row := row) (src := src) (depth := 29) env
    (fun _ mem => read _ (List.mem_append_right _ mem))
  have restrictBit {b : Bit A} {P : A → Prop} (simple : BitsTest.Reads src b.value 29 b.check) :
      BitsTest.Reads src (restrict P b).value 29 (restrict P b).check :=
    Observed.reads_restrict simple (fun _ h => h.2)
  intro bit mem
  rcases List.mem_append.mp mem with front | rest
  · rcases List.mem_append.mp front with header | key
    · exact tag _ header
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp key
    exact restrictBit (read b (List.mem_append_left _ hb))
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp rest
  rcases List.mem_cons.mp hb with rfl | dig
  · exact restrictBit (wide _ List.mem_cons_self)
  exact restrictBit (dgs b dig)

public theorem Located.keep (ready : Located row (fun u => gates (input u) base)) (rest : Code) :
    Located row (fun u => gates (input u) (base ++ rest)) := by
  obtain ⟨mat,addr,⟨pin,wide⟩,pair,tag,req⟩ := ready
  exact ⟨keep_bytes mat rest,keep_word addr rest,
    ⟨rest.length+pin,fun u => (keep_wire _ _ _ _ _).trans (wide u)⟩,
    keep_word pair rest,rest.length+tag,fun u => (keep_wire _ _ _ _ _).trans (req u)⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
