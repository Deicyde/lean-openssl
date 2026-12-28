module

public import TlsAuthentication.Foundations.CaExactNetwork
public import TlsAuthentication.Foundations.CopyMove
import all TlsAuthentication.Foundations.CopyMove
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.LookupBytes
import all TlsAuthentication.Foundations.Extract
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all Endian
import all EndianTheorems

/-!
# Copying an arbitrary field of the public CA input

The source is the raw bit sequence used by Circuit.octets. The certificate
need not be stored as a TLS CertificateEntry. We supply the three-byte
header ourselves. All addresses, including those in the output, are paid
for by the same network-round and CA work estimates as before.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Circuit Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation
open Oracle.CopyMove Lookup

@[expose] public def rawBits (bs : Bytes) : Bits :=
  bs.flatMap fun b => (List.range 8).map b.toNat.testBit

private def header (n : Nat) : Bytes :=
  Spec.Endian.beFixedBytes (lengthFieldWidth (2^24-1))
    ⟨n % UInt8.size ^ lengthFieldWidth (2^24-1),Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

private theorem header_length (n : Nat) : (header n).length = 3 := by
  rw [header,Spec.Endian.length_beFixedBytes]
  decide +kernel

private theorem header_ok (bs : Bytes) (small : bs.length ≤ 16384) :
    candidateAt (header bs.length ++ bs) 0 = bs := by
  have flat : bs.flatMap Codec.encode = bs := List.flatMap_singleton' _
  let field : Vec UInt8 0 (2^24-1) := ⟨bs,Nat.zero_le _,by rw [flat]; omega⟩
  have h : Codec.encode field = header bs.length ++ bs := by
    change field.encode = _
    simp only [Vec.encode,Vec.contents,field,flat]
    rfl
  have read : Codec.decode (header bs.length ++ bs) = some (field,[]) :=
    (LawfulCodec.decode_eq_some_iff _ _ _).mpr (by rw [List.append_nil,h])
  rw [candidateAt,List.drop_zero,read]

private def pinsAt (base n : Nat) := (List.range (8*n)).map (fun j => base + j + 2)

private theorem allowedAt {base : Nat} (low : base ≤ 2^88) (n : Nat) :
    Admissible (pinsAt base n) := by
  intro j p eq
  unfold pinsAt at eq
  have hj : j < 8*n := by
    have len := List.getElem?_eq_some_iff.mp eq
    simpa only [List.length_map,List.length_range] using len.choose
  rw [List.getElem?_map,List.getElem?_range hj,Option.map_some] at eq
  cases eq
  omega

private theorem raw_length (bs : Bytes) : (rawBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold rawBits at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem read_bits (pre post : Bits) (bs : Bytes) :
    tape (pinsAt pre.length bs.length) (pre ++ rawBits bs ++ post) = rawBits bs := by
  apply List.ext_getElem (by simp [tape,pinsAt,raw_length])
  intro i hi hi'
  simp only [tape,pinsAt,List.getElem_map,List.getElem_range]
  change wire (pre ++ rawBits bs ++ post) (pre.length+i) = _
  rw [wire,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi',List.getElem?_eq_getElem hi']
  rfl

private def word (j : Nat) := (Vector.range 8).map (fun k => 8*j+k+2)

private theorem raw_bit (bs : Bytes) (j : Nat) (hj : j < bs.length) (k : Nat) (hk : k < 8) :
    wire (rawBits bs) (8*j+k) = bs[j].toNat.testBit k := by
  induction bs generalizing j with
  | nil => contradiction
  | cons b bs ih =>
    have len : ((List.range 8).map b.toNat.testBit).length = 8 := by simp
    cases j with
    | zero =>
      simp only [wire,rawBits,List.flatMap_cons,Nat.mul_zero,Nat.zero_add,
        List.getElem?_append_left (by omega : k < ((List.range 8).map b.toNat.testBit).length),
        List.getElem?_map,List.getElem?_range hk,Option.map_some,Option.getD_some,List.getElem_cons_zero]
    | succ j =>
      simp only [wire,rawBits,List.flatMap_cons,Nat.mul_succ,
        List.getElem?_append_right (by omega : ((List.range 8).map b.toNat.testBit).length ≤ 8*j+8+k),
        len,show 8*j+8+k-8 = 8*j+k by omega,List.getElem_cons_succ]
      exact ih j (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj)

private def copyRound (n : Nat) : Round :=
  ⟨[],#v[0,0,0],[],(literal 15 (3+n)).toList,
    ((header n).map (fun b => literal 8 b.toNat)) ++ (List.range n).map word⟩

private theorem copy_read (bs : Bytes) (small : bs.length ≤ 16384) :
    Oracle.payload (gates (rawBits bs) []) (copyRound bs.length) = header bs.length ++ bs := by
  have fit : 3 + bs.length < 2^15 := by omega
  simp only [Oracle.payload,copyRound,read_literal _ _ _ fit]
  rw [List.take_of_length_le (by simp only [List.length_append,List.length_map,header_length,
    List.length_range,Nat.le_refl]),List.map_append]
  congr 1
  · rw [List.map_map]
    conv => rhs; rw [← List.map_id (header bs.length)]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply,read_literal _ 8 b.toNat b.toNat_lt,UInt8.ofNat_toNat,id_eq]
  · apply List.ext_getElem (by simp)
    intro j hj hj'
    simp only [List.getElem_map,List.getElem_range]
    apply Eq.trans _ (UInt8.ofNat_toNat (x := bs[j]))
    apply congrArg UInt8.ofNat
    apply read_exact
    · rw [Vector.length_toList]; exact UInt8.toNat_lt _
    · intro k hk
      rw [Vector.length_toList] at hk
      simp only [word,Vector.getElem_toList,Vector.getElem_map,Vector.getElem_range]
      exact raw_bit bs j hj' k hk

private theorem copy_size {n : Nat} (small : n ≤ 16384) :
    (copyRound n).size ≤ 2^24 := by
  let vs := (copyRound n).packet
  have len : vs.length = 3 + n := by
    simp only [vs,copyRound,List.length_append,List.length_map,header_length,List.length_range]
  have maxAddr : ∀ j ∈ vs.flatMap Vector.toList, j ≤ 131074 := by
    intro j hj
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hj
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      exact Nat.le_trans (literal_small mem) (by decide)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
    have := List.mem_range.mp hi
    rw [Vector.length_toList] at hk
    simp only [word,Vector.getElem_toList,Vector.getElem_map,Vector.getElem_range]
    omega
  have price := cost_le _ _ _ (Extract.Replay.flat_length vs) maxAddr
  have paid := Nat.le_trans price (addressCost_mono (Nat.mul_le_mul_left 8
    (show vs.length ≤ 16387 by omega)) (Nat.le_refl _))
  have bound := Nat.le_trans paid (by decide +kernel : addressCost (8*16387) 131074 ≤ 5000000)
  have count := literal_cost 15 (3+n)
  have tag : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := by decide +kernel
  have empty : indicesSize [] = 3 := rfl
  simp only [vs,Round.size,copyRound,List.flatMap_nil,tag,empty] at bound ⊢
  omega

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {l : Limits}

/-- The publicly chosen bit position and byte length are the only
parameters. The declared size is the original network allowance. -/
public def visible (room : 2^24 ≤ l.work) (base n : Nat) (low : base ≤ 2^88)
    (small : n ≤ 16384) : Trial l :=
  ⟨copyRound n,pinsAt base n,0,Nat.le_trans (copy_size small) room,allowedAt low n⟩

public theorem visible_candidate (room : 2^24 ≤ l.work) (pre post : Bits) (bs : Bytes)
    (low : pre.length ≤ 2^88) (small : bs.length ≤ 16384) :
    (visible (l := l) room pre.length bs.length low small).candidate (pre ++ rawBits bs ++ post) =
      bs := by
  unfold visible Trial.candidate
  simp only [read_bits]
  exact (congrArg (fun body => candidateAt body 0) (copy_read bs small)).trans (header_ok bs small)

/-- This mass bound covers raw DER strings, even when they occur in a
different part of the game input than the public certificate directory. -/
public theorem visible_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (base n : Advice d → Nat) (low : ∀ z, base z ≤ 2^88) (small : ∀ z, n z ≤ 16384) :
    d.law.probability (fun ω => ∃ pre post raw,
      authorityInput d.game en.book ω = pre ++ rawBits raw ++ post ∧
      pre.length = base (advice d plan ω) ∧ raw.length = n (advice d plan ω) ∧
      (en.book ω).Forgery raw) ≤ e.authority := by
  let s := fun z => visible (l := d.limits) env.cost.traffic (base z) (n z) (low z) (small z)
  refine Rat.le_trans ?_ (hit_bound env ca s)
  rw [← Rat.add_zero (d.law.probability (Hit d plan en s)),← d.law.probability_false]
  apply d.law.probability_le_add
  rintro ω _ _ ⟨pre,post,raw,eq,left,right,valid⟩
  unfold Hit s
  have h₁ := low (advice d plan ω)
  have h₂ := small (advice d plan ω)
  rw [← left] at h₁
  rw [← right] at h₂
  have copy := visible_candidate (l := d.limits) env.cost.traffic pre post raw h₁ h₂
  simp only [visible,Trial.candidate] at copy ⊢
  rw [left,right] at copy
  rw [eq,copy]
  exact valid

end TlsAuthentication.Foundations.Authority.Exact
