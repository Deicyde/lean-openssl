module

public import TlsAuthentication.Foundations.SignPacketHeader
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Client
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Locating the first two protected handshake headers

Read the length of EncryptedExtensions at the start of the plaintext.
The following message is CertificateRequest or Certificate. Bit two
of its type byte distinguishes these cases. Its length is available
at the same relative address on either path.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

@[expose] public noncomputable def extLen (u : Supported d plan q a z) : Nat :=
  (stream u).extensions.toHandshake.body.items.length

@[expose] public noncomputable def reqSpan (u : Supported d plan q a z) : Nat :=
  ((stream u).request.toList.flatMap fun m => Wire.bytes m.toHandshake).length

@[expose] public noncomputable def isReq (u : Supported d plan q a z) : Bool :=
  (stream u).request.isSome

@[expose] public noncomputable def nextLen (u : Supported d plan q a z) : Nat :=
  if isReq u then reqSpan u - 4 else certificateLength u

private theorem body_bound (m : Handshake) : m.body.items.length < 2^24 := by
  have le := m.body.le_ceiling
  rw [show m.body.items.flatMap Codec.encode = m.body.items from List.flatMap_singleton' _] at le
  omega

private theorem byte_length (m : Handshake) : (Wire.bytes m).length = m.body.items.length + 4 := by
  rw [Wire.bytes,Wire.frame,List.length_append,Nat.add_comm]
  rfl

public theorem ext_bound (u : Supported d plan q a z) : extLen u < 2^24 :=
  body_bound _

public theorem req_bound (u : Supported d plan q a z) : reqSpan u < 2^25 := by
  unfold reqSpan
  cases (stream u).request with
  | none => exact (by decide : 0 < 2^25)
  | some req =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,byte_length]
    have := body_bound req.toHandshake
    omega

public theorem req_absent (u : Supported d plan q a z) (no : isReq u = false) :
    reqSpan u = 0 := by
  unfold reqSpan isReq at *
  cases h : (stream u).request <;> simp_all

public theorem req_size (u : Supported d plan q a z) (yes : isReq u = true) :
    4 ≤ reqSpan u := by
  unfold reqSpan isReq at *
  cases h : (stream u).request <;> simp_all [byte_length]

public theorem front_eq (u : Supported d plan q a z) :
    front u = (extLen u + 4) + reqSpan u := by
  rw [front,List.length_append,byte_length]
  rfl

public theorem front_bound (u : Supported d plan q a z) : front u < 2^26 := by
  rw [front_eq]
  have := ext_bound u
  have := req_bound u
  omega

private noncomputable def following (u : Supported d plan q a z) : Handshake :=
  ((stream u).request.getD (stream u).certificate).toHandshake

private theorem following_length (u : Supported d plan q a z) :
    (following u).body.items.length = nextLen u := by
  unfold following nextLen isReq reqSpan certificateLength
  cases (stream u).request <;> simp [byte_length]

private theorem following_frame (u : Supported d plan q a z) :
    ∃ tail : Bytes, raw u = Wire.bytes (stream u).extensions.toHandshake ++
      (Wire.bytes (following u) ++ tail) := by
  unfold following raw Wire.encryptedFlight
  cases (stream u).request <;> simp only [Option.toList_none,Option.toList_some,
    Option.getD_none,Option.getD_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] <;> exact ⟨_,rfl⟩

public theorem next_bound (u : Supported d plan q a z) : nextLen u < 2^24 :=
  (following_length u) ▸ body_bound (following u)

public theorem front_next (u : Supported d plan q a z) (yes : isReq u = true) :
    front u = extLen u + nextLen u + 8 := by
  rw [front_eq,nextLen,ite_eq_left yes]
  have := req_size u yes
  omega

public theorem offset_next (u : Supported d plan q a z) :
    offset u = (extLen u + nextLen u + 8) + (if isReq u then certificateLength u + 4 else 0) := by
  rw [offset_eq]
  cases yes : isReq u with
  | false =>
    rw [front_eq,req_absent u yes,nextLen,yes]
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  | true =>
    rw [front_next u yes,ite_eq_left rfl]
    omega

private theorem header_at (m : Handshake) (tail : Bytes) (j : Fin 24) :
    position j.val < (Wire.bytes m ++ tail).length ∧
    ((Wire.bytes m ++ tail)[position j.val]?.getD 0).toNat.testBit (j.val%8) =
      m.body.items.length.testBit j.val := by
  have small : position j.val ≤ 3 := by unfold position; split; decide; split <;> decide
  have fit : position j.val < (Wire.bytes m).length := by rw [byte_length]; omega
  constructor
  · rw [List.length_append]; omega
  rw [List.getElem?_append_left fit]
  unfold position
  split
  · change (UInt8.ofNat m.body.items.length).toNat.testBit (j.val%8) = _
    rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      Nat.mod_eq_of_lt (by omega)]
  split
  · change (UInt8.ofNat (m.body.items.length / 2^8)).toNat.testBit (j.val%8) = _
    rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
      Nat.testBit_div_two_pow,show j.val%8+8=j.val by omega]
  change (UInt8.ofNat (m.body.items.length / 2^16)).toNat.testBit (j.val%8) = _
  rw [UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
    Nat.testBit_div_two_pow,show j.val%8+16=j.val by omega]

public theorem ext_header (u : Supported d plan q a z) (j : Fin 24) :
    position j.val < (raw u).length ∧
    ((raw u)[position j.val]?.getD 0).toNat.testBit (j.val%8) = (extLen u).testBit j.val := by
  obtain ⟨tail,eq⟩ := following_frame u
  rw [eq]
  exact header_at _ _ j

public theorem next_header (u : Supported d plan q a z) (j : Fin 24) :
    extLen u + 4 + position j.val < (raw u).length ∧
    ((raw u)[extLen u + 4 + position j.val]?.getD 0).toNat.testBit (j.val%8) =
      (nextLen u).testBit j.val := by
  obtain ⟨tail,eq⟩ := following_frame u
  have len : (Wire.bytes (stream u).extensions.toHandshake).length = extLen u + 4 := byte_length _
  obtain ⟨bound,bit⟩ := header_at (following u) tail j
  rw [eq,← len,List.length_append,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,← following_length]
  exact ⟨Nat.add_lt_add_left bound _,bit⟩

public theorem req_header (u : Supported d plan q a z) (yes : isReq u = true) (j : Fin 24) :
    extLen u + 4 + position j.val < (raw u).length ∧
    ((raw u)[extLen u + 4 + position j.val]?.getD 0).toNat.testBit (j.val%8) =
      (reqSpan u - 4).testBit j.val := by
  have ok := next_header u j
  rwa [nextLen,ite_eq_left yes] at ok

public theorem req_tag (_env : Conditional.Environment d plan en q) (u : Supported d plan q a z) :
    extLen u + 4 < (raw u).length ∧
    ((raw u)[extLen u + 4]?.getD 0).toNat.testBit 2 = isReq u := by
  obtain ⟨tail,eq⟩ := following_frame u
  have len : (Wire.bytes (stream u).extensions.toHandshake).length = extLen u + 4 := byte_length _
  have valid : (stream u).Valid := by
    obtain ⟨_,_,x,run,_,_,last,t,b,w,cap,_⟩ := u.property.2
    rw [stream_eq u run cap]
    exact Recorder.valid_wire cap.2.2.2.2.1 cap.2.2.2.2.2.1
  rw [eq,← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  constructor
  · rw [List.length_append,List.length_append,byte_length (following u)]
    omega
  change (following u).msg_type.toNat.testBit 2 = isReq u
  unfold following isReq
  cases req : (stream u).request with
  | none =>
    change (stream u).certificate.msg_type.toNat.testBit 2 = false
    rw [valid.2.2.2.2.2.1]
    decide +kernel
  | some m =>
    change m.msg_type.toNat.testBit 2 = true
    rw [valid.2.2.2.2.1 m req]
    decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
