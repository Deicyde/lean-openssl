module

public import TlsAuthentication.Foundations.SignLocatePair
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Reading the Certificate frame on both request paths

The first probe selects a 24-bit or 25-bit address. One final probe
then reads the requested length or body bit from the protected stream.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {src : A → Bits}

public theorem certificate_byte (v : Supported d plan q a z)
    {j : Nat} (lt : j < (stream v).certificate.body.items.length) :
    front v + (4+j) < (raw v).length ∧
    (raw v)[front v + (4+j)]? = (stream v).certificate.body.items[j]? := by
  let head := Wire.bytes (stream v).extensions.toHandshake ++
    (stream v).request.toList.flatMap (fun m => Wire.bytes m.toHandshake)
  let tail := Wire.bytes (stream v).signature.toHandshake ++ Wire.bytes (stream v).finished.toHandshake
  let m := (stream v).certificate.toHandshake
  let hdr : Bytes := [m.msg_type, UInt8.ofNat (m.body.items.length / 65536),
    UInt8.ofNat (m.body.items.length / 256),UInt8.ofNat m.body.items.length]
  have eq : raw v = head ++ (hdr ++ ((stream v).certificate.body.items ++ tail)) := by
    have frame : Wire.bytes (stream v).certificate.toHandshake =
        hdr ++ (stream v).certificate.body.items := rfl
    simp only [raw,Wire.encryptedFlight,head,tail,frame,List.append_assoc]
  have initial : front v = head.length := rfl
  have width : hdr.length = 4 := rfl
  rw [eq,initial]
  constructor
  · simp only [List.length_append,width]
    omega
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega),width,Nat.add_sub_cancel_left,List.getElem?_append_left lt]

public theorem certificate_probe (mat : Material row src)
    (pair : Available src 25 (pairLength ∘ row)) {pin : Nat}
    (tag : ∀ u, wire (src u) pin = isReq (row u)) (delta : Nat) (b : Fin 8)
    {check : A → Prop} {want : A → Bool}
    (read : ∀ u, check u → front (row u) + delta < (raw (row u)).length ∧
      ((raw (row u))[front (row u) + delta]?.getD 0).toNat.testBit b.val = want u) :
    BitsTest.Reads src want 27 check := by
  refine ⟨pin,?_⟩
  intro branch
  cases branch with
  | false =>
    apply Observed.reads_weaken (depth := 25) _ (by decide)
    apply probe_byte mat (first_length mat) (fun u => ext_bound (row u))
      (fun n => n+4+delta) b
    rintro u ⟨yes,no⟩
    have ok := read u yes
    rw [front_eq,req_absent (row u) ((tag u).symm.trans no),Nat.add_zero] at ok
    exact ok
  | true =>
    apply probe_byte mat pair (fun u => pair_bound (row u)) (fun n => n+8+delta) b
    rintro u ⟨yes,req⟩
    have ok := read u yes
    rw [front_next (row u) ((tag u).symm.trans req)] at ok
    exact ok

public theorem body_probe (mat : Material row src)
    (pair : Available src 25 (pairLength ∘ row)) {pin : Nat}
    (tag : ∀ u, wire (src u) pin = isReq (row u)) (j : Nat) (b : Fin 8) :
    BitsTest.Reads src
      (fun u => ((stream (row u)).certificate.body.items[j]?.getD 0).toNat.testBit b.val) 27
      (fun u => j < (stream (row u)).certificate.body.items.length) := by
  apply certificate_probe mat pair tag (4+j) b
  intro u lt
  obtain ⟨bound,byte⟩ := certificate_byte (row u) lt
  exact ⟨bound,by rw [byte]⟩

public theorem body_length_probe (mat : Material row src)
    (pair : Available src 25 (pairLength ∘ row)) {pin : Nat}
    (tag : ∀ u, wire (src u) pin = isReq (row u)) (j : Fin 24) :
    BitsTest.Reads src (fun u => (certificateLength (row u)).testBit j.val) 27 (fun _ => True) :=
  certificate_probe mat pair tag (position j.val) ⟨j.val % 8,by omega⟩
    (fun u _ => certificate_header (row u) j)

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
