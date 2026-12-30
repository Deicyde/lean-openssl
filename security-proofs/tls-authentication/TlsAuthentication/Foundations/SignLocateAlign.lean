module

public import TlsAuthentication.Foundations.SignLocateShift
public import TlsAuthentication.Foundations.SignLocateFront
public import TlsAuthentication.Foundations.SignLocateSpan
public import TlsAuthentication.Foundations.SignLocateAnswer
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # All Certificate bytes in parallel from the reassembled flight -/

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

@[expose] public noncomputable def certData (u : Supported d plan q a z) :=
  (stream u).certificate.body.items

@[expose] public def CertificateView (row : A → Supported d plan q a z) (src : A → Bits) :=
  Available src 24 (certificateLength ∘ row) ∧
    Window (certData ∘ row) src (fun _ => 0)

public theorem certificate_view
    (window : Window (raw ∘ row) src (front ∘ row)) :
    CertificateView row src := by
  constructor
  · intro j
    obtain ⟨i,read⟩ := window (position j.val) ⟨j.val%8,by omega⟩
    exact ⟨i,fun u => (read u (certificate_header (row u) j).1).trans
      (certificate_header (row u) j).2⟩
  intro j b
  obtain ⟨i,read⟩ := window (4+j) b
  refine ⟨i,fun u hu => ?_⟩
  rw [Nat.zero_add] at hu
  obtain ⟨valid,eq⟩ := certificate_byte (row u) hu
  rw [read u valid]
  simp only [Function.comp_apply,certData,eq,Nat.zero_add]

public theorem CertificateView.keep
    (h : CertificateView row (fun u => gates (input u) base)) (rest : Code) :
    CertificateView row (fun u => gates (input u) (base ++ rest)) :=
  ⟨keep_word h.1 rest,h.2.keep rest⟩

public theorem align_certificate (seen : Located row (fun u => gates (input u) base)) :
    ∃ tail : Code, tail.length ≤ 1000 + 26 * (48 * 2^26) ∧
      CertificateView row (fun u => gates (input u) (base ++ tail)) := by
  obtain ⟨first,len,addr⟩ := locate_front seen
  have mat := keep_bytes seen.1 first
  have start : Window (raw ∘ row) (fun u => gates (input u) (base ++ first)) (fun _ => 0) := by
    simpa only [Window,Nat.zero_add,Function.comp_apply] using
      (show ∀ j, ∀ b : Fin 8, ∃ i, ∀ u, j < (raw (row u)).length →
        wire (gates (input u) (base ++ first)) i =
          ((raw (row u))[j]?.getD 0).toNat.testBit b.val from mat)
  obtain ⟨shift,cost,ok⟩ := slide_word (fun u => raw_bound_26 (row u)) start addr
    (fun u => front_bound (row u))
  refine ⟨first ++ shift,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add len cost
  rw [← List.append_assoc]
  exact certificate_view ok

/-- Despite the variable start, the positioning cost applies once to
the whole Certificate message. Each valid byte then has fixed wires. -/
public theorem align_cost :
    2 * (1000 + 26 * (48 * 2^26)) * (4*40+13) ≤ 27 * 2^40 := by
  decide +kernel

public theorem exposed_certificate (width : ∀ u, (input u).length ≤ 2^40 * 2^40)
    (paid : fee base ≤ 681*2^40)
    (seen : Located row (fun u => gates (input u) base)) :
    ∃ rest : Code, fee rest ≤ 27*2^40 ∧
      CertificateView row (fun u => gates (input u) (base ++ rest)) := by
  obtain ⟨tail,len,view⟩ := align_certificate seen
  have count := Authority.Machine.gate_count_fee base
  obtain ⟨rest,_,price,same⟩ := clean_append (n := 2^40) (by decide +kernel)
    (tail := tail) (base := base) width (by omega)
  rw [show (2^40 : Nat).log2 = 40 by decide +kernel] at price
  refine ⟨rest,Nat.le_trans price (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 len)) align_cost),?_⟩
  rw [show (fun u => gates (input u) (base ++ rest)) =
    (fun u => gates (input u) (base ++ tail)) from funext same]
  exact view

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
