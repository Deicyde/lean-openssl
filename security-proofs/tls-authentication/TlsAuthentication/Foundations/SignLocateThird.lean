module

public import TlsAuthentication.Foundations.SignLocatePair
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit

/-! # Reading the third frame only on flights with CertificateRequest -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

@[expose] public noncomputable def certBits (row : A → Supported d plan q a z) :=
  List.ofFn (fun j : Fin 24 =>
    (⟨fun u => isReq (row u),fun u => (certificateLength (row u)).testBit j.val⟩ : Bit A))

public theorem third_reads (mat : Material row src)
    (pair : Available src 25 (pairLength ∘ row)) :
    Simple src (certBits row) 26 := by
  intro bit mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  refine probe_byte mat pair (fun u => pair_bound (row u))
    (fun p => p+8+position j.val) ⟨j.val%8,by omega⟩ ?_
  intro u yes
  have header := certificate_header (row u) j
  rw [front_next _ yes] at header
  exact header

@[expose] public noncomputable def extraBody (u : Supported d plan q a z) :=
  if isReq u then certificateLength u else 0

@[expose] public noncomputable def framingBytes (u : Supported d plan q a z) :=
  if isReq u then 12 else 8

public theorem offset_total (u : Supported d plan q a z) :
    offset u = pairLength u + extraBody u + framingBytes u := by
  rw [offset_next,extraBody,framingBytes,pairLength]
  split <;> omega

/-- A single selector per bit sets the unneeded length to zero. -/
public theorem extra_reads {pin : Nat}
    (yes : ∀ u, wire (src u) pin = isReq (row u))
    (third : BitsTest.Visible src (certBits row)) :
    Simple src (digits 26 (extraBody ∘ row) ++ digits 26 (framingBytes ∘ row)) 2 := by
  intro bit mem
  rcases List.mem_append.mp mem with len | frame
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp len
    refine ⟨pin,fun b => ?_⟩
    cases b with
    | false =>
      apply constant_bit false
      intro u hu
      have no := (yes u).symm.trans hu.2
      simp [extraBody,no]
    | true =>
      by_cases lt : j.val < 24
      · obtain ⟨i,read⟩ := third _ (List.mem_ofFn.mpr ⟨⟨j.val,lt⟩,rfl⟩)
        refine read_bit i (by decide) ?_
        intro u hu
        have used := (yes u).symm.trans hu.2
        change wire (src u) i = (extraBody (row u)).testBit j.val
        rw [extraBody,ite_eq_left used]
        exact read u used
      apply constant_bit false
      intro u hu
      change (extraBody (row u)).testBit j.val = _
      rw [extraBody,ite_eq_left ((yes u).symm.trans hu.2)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (certificate_bound _)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt lt)))
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp frame
  refine ⟨pin,fun b => constant_bit ((if b then 12 else 8 : Nat).testBit j.val) ?_⟩
  intro u hu
  change (framingBytes (row u)).testBit j.val = _
  rw [framingBytes,(yes u).symm.trans hu.2]

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
