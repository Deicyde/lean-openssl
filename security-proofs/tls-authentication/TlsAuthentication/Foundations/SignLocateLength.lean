module

public import TlsAuthentication.Foundations.SignLocateAdd
public import TlsAuthentication.Foundations.SignLocateWire
public import TlsAuthentication.Foundations.SignHandleLength
import all TlsAuthentication.Foundations.SignPacketOffset
import all TlsAuthentication.Foundations.SignBitsFields

/-!
# Reading the terminal signature length and adding its offset

Verification bounds the payload by 2048 bytes, so the low twelve bits of
the two length octets suffice. The sum is kept in the same 26-bit address
space as the three handshake frames preceding CertificateVerify.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {input : A → Bits} {base : Code}

/-- The first byte after the full message, including its header, fits. -/
public theorem signature_end_bound (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) :
    offset v + (needed a.val.length v).right.length + 8 < 2^26 := by
  have frontSize := frame_bound (stream v).extensions.toHandshake
  have certSize := frame_bound (stream v).certificate.toHandshake
  have sigSize := terminal_signature_length env v
  unfold offset preceding
  cases (stream v).request with
  | none =>
    simp only [Option.toList_none,List.flatMap_nil,List.length_append,List.length_nil]
    omega
  | some req =>
    have requestSize := frame_bound req.toHandshake
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_nil]
    omega

public theorem signature_length_bound (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) :
    offset v + (needed a.val.length v).right.length < 2^26 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (signature_end_bound env v)

public theorem signature_word (env : Conditional.Environment d plan en q)
    (material : Material row (fun u => gates (input u) base))
    (idx : Available (fun u => gates (input u) base) 26 (offset ∘ row)) :
    ∃ tail : Code, tail.length ≤ 12 * gatesFor 27 ∧
      Available (fun u => gates (input u) (base ++ tail)) 26
        (fun u => (needed a.val.length (row u)).right.length) := by
  let len (u : A) := (needed a.val.length (row u)).right.length
  have easy : Simple (fun u => gates (input u) base) (digits 12 len) 27 := by
    intro f mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    apply simple_right (width := 0) env material (address_word idx) (by decide)
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨j.val,by omega⟩,rfl⟩)
  obtain ⟨tail,cost,seen⟩ := compute_suffix (input := input) base easy
  rw [digits,List.length_ofFn,Nat.mul_comm] at cost
  have small (u : A) : len u < 2^12 :=
    Nat.lt_of_le_of_lt (terminal_signature_length env (row u)) (by decide)
  exact ⟨tail,cost,widen_word (BitsTest.read_digits seen) small 26⟩

public theorem signature_length (env : Conditional.Environment d plan en q)
    (material : Material row (fun u => gates (input u) base))
    (idx : Available (fun u => gates (input u) base) 26 (offset ∘ row)) :
    ∃ tail : Code, tail.length ≤ 12 * gatesFor 27 + 9*26 ∧
      Available (fun u => gates (input u) (base ++ tail)) 26
        (fun u => offset (row u) + (needed a.val.length (row u)).right.length) := by
  obtain ⟨len,cost,word⟩ := signature_word env material idx
  obtain ⟨adder,price,sum⟩ := add_word_nine (keep_word idx len) word
  refine ⟨len ++ adder,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add cost price
  rw [← List.append_assoc]
  exact sum

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
