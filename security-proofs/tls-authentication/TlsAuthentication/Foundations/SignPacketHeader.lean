module

public import TlsAuthentication.Foundations.SignPacketSimple
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Finding CertificateVerify from the preceding Certificate length field

A fixed Certificate start allows all 24 length bits to be read directly
from the same stream. When the possible body sizes fit in eight consecutive
values, three low bits suffice even across a byte boundary.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Spec.Tlsext Spec.Tlsext.Presentation

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {src : A → Bits} {k pos : Nat}

@[expose] public noncomputable def front (v : Supported d plan q a z) : Nat :=
  (Wire.bytes (stream v).extensions.toHandshake ++
    (stream v).request.toList.flatMap (fun m => Wire.bytes m.toHandshake)).length

@[expose] public noncomputable def certificateLength (v : Supported d plan q a z) : Nat :=
  (stream v).certificate.toHandshake.body.items.length

public theorem certificate_bound (v : Supported d plan q a z) : certificateLength v < 2^24 := by
  let m := (stream v).certificate.toHandshake
  have le := m.body.le_ceiling
  rw [show m.body.items.flatMap Codec.encode = m.body.items from List.flatMap_singleton' _] at le
  change m.body.items.length < 2^24
  omega

public theorem offset_eq (v : Supported d plan q a z) :
    offset v = front v + (4 + certificateLength v) := by
  rw [offset,preceding,List.length_append]
  congr 1
  rw [Wire.bytes,Wire.frame,List.length_append]
  rfl

@[expose] public def position (j : Nat) := if j < 8 then 3 else if j < 16 then 2 else 1

public theorem certificate_header (v : Supported d plan q a z) (j : Fin 24) :
    front v + position j.val < (raw v).length ∧
    ((raw v)[front v + position j.val]?.getD 0).toNat.testBit (j.val%8) =
      (certificateLength v).testBit j.val := by
  let head := Wire.bytes (stream v).extensions.toHandshake ++
    (stream v).request.toList.flatMap (fun m => Wire.bytes m.toHandshake)
  let c := Wire.bytes (stream v).certificate.toHandshake
  let tail := Wire.bytes (stream v).signature.toHandshake ++ Wire.bytes (stream v).finished.toHandshake
  have eq : raw v = head ++ (c ++ tail) := by
    simp only [raw,Wire.encryptedFlight,head,c,tail,List.append_assoc]
  have len : c.length = 4 + certificateLength v := by
    unfold c Wire.bytes Wire.frame
    rw [List.length_append]
    rfl
  have small : position j.val ≤ 3 := by unfold position; split; decide; split <;> decide
  have initial : front v = head.length := rfl
  rw [eq,initial]
  constructor
  · simp only [List.length_append,len]
    omega
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega : position j.val < c.length)]
  unfold position
  split
  · change (UInt8.ofNat (certificateLength v)).toNat.testBit (j.val%8) = _
    rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      Nat.mod_eq_of_lt (by omega)]
  split
  · change (UInt8.ofNat (certificateLength v / 2^8)).toNat.testBit (j.val%8) = _
    rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      Nat.testBit_div_two_pow,show j.val%8+8=j.val by omega]
  change (UInt8.ofNat (certificateLength v / 2^16)).toNat.testBit (j.val%8) = _
  rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
    Nat.testBit_div_two_pow,show j.val%8+16=j.val by omega]

public theorem certificate_wires (material : Material row src)
    (start : ∀ u, front (row u) = pos) :
    Available src 24 (certificateLength ∘ row) := by
  intro j
  obtain ⟨i,h⟩ := material (pos + position j.val) ⟨j.val%8,by omega⟩
  refine ⟨i,?_⟩
  intro u
  have field := certificate_header (row u) j
  rw [start u] at field
  exact (h u field.1).trans field.2

/-- The address information comes entirely from the frame header. -/
public theorem address_header (material : Material row src)
    (start : ∀ u, front (row u) = pos)
    (small : k ≤ 24)
    (distinct : ∀ u v, certificateLength (row u) % 2^k = certificateLength (row v) % 2^k →
      certificateLength (row u) = certificateLength (row v)) :
    Address row src k := by
  have bits := certificate_wires material start
  let pick := fun j : Fin k => (bits ⟨j.val,Nat.lt_of_lt_of_le j.isLt small⟩).choose
  refine ⟨List.ofFn pick,by simp only [List.length_ofFn,Nat.le_refl],?_⟩
  intro u v equal
  rw [offset_eq,offset_eq,start,start]
  congr 2
  apply distinct
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases lt : j < k
  · rw [decide_eq_true lt,Bool.true_and,Bool.true_and]
    let w : Fin 24 := ⟨j,Nat.lt_of_lt_of_le lt small⟩
    exact ((bits w).choose_spec u).symm.trans ((equal (pick ⟨j,lt⟩)
      (List.mem_ofFn.mpr ⟨⟨j,lt⟩,rfl⟩)).trans ((bits w).choose_spec v))
  rw [decide_eq_false lt,Bool.false_and,Bool.false_and]

public theorem address_certificate (material : Material row src)
    (start : ∀ u, front (row u) = pos) : Address row src 24 :=
  address_header material start (Nat.le_refl _) (fun u v h => by
    rwa [Nat.mod_eq_of_lt (certificate_bound _),Nat.mod_eq_of_lt (certificate_bound _)] at h)

public theorem address_eight (material : Material row src)
    (start : ∀ u, front (row u) = pos) {n : Nat}
    (window : ∀ u, n ≤ certificateLength (row u) ∧ certificateLength (row u) < n+8) :
    Address row src 3 := by
  refine address_header material start (by decide) ?_
  intro u v h
  have := window u
  have := window v
  omega

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
