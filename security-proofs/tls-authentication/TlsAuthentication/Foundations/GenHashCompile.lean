module

public import TlsAuthentication.Foundations.TranscriptSelect
public import TlsAuthentication.Foundations.SignBitsProgram
import all TlsAuthentication.Foundations.GeneratorMatchWire
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignBitsInstruction
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineBill
import all TlsAuthentication.Foundations.Oracle

/-!
# Three variable-width rounds for a transcript replay

Each field has a separately chosen maximum payload, preprocessing
circuit and decision depth. All three circuits read only the public
32-byte challenge. The first query receives no additional input from
the transcript game, so both terminal halves use exactly the same
encoded challenge. The unused half of the first query costs 26.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Origins Origins.TranscriptReplay Signatures.Order BitsTest

variable {A : Type} {q : Resources} {nonce out : A → Bytes} {fields : A → Fields} {fee : Nat}

@[expose] public def hashBill (q : Resources) (width depth base : Nat) :=
  bill q.endpoint (backCost width depth base) (tailCount width)

@[expose] public def HashPart (q : Resources) (nonce out : A → Bytes) (fee : Nat) : Prop :=
  ∃ width depth base, width ≤ 65535 ∧ (∀ u, (out u).length ≤ width) ∧
    backCost width depth base ≤ q.endpoint*q.endpoint ∧ hashBill q width depth base ≤ fee ∧
    Testable depth base (octets ∘ nonce) (bytes width out)

@[expose] public def HashCode (q : Resources) (nonce : A → Bytes) (fields : A → Fields) : Prop :=
  2^24 ≤ q.endpoint ∧ ∃ first client server,
    first + 26 + (client + server) ≤ q.work ∧
    HashPart q nonce (fun u => (fields u).first) first ∧
    HashPart q nonce (fun u => (fields u).client) client ∧
    HashPart q nonce (fun u => (fields u).server) server

public theorem HashPart.compile (test : HashPart q nonce out fee)
    (low : 2^24 ≤ q.endpoint) (len : ∀ u, (nonce u).length = 32) :
    ∃ r : Round, r.size ≤ fee ∧
      ∀ u, Oracle.payload (gates (octets (nonce u)) r.code) r = out u := by
  obtain ⟨width,depth,base,short,size,room,paid,code,count,simple⟩ := test
  obtain ⟨generated,limit,visible⟩ := compute (input := octets ∘ nonce) code simple
  let moves : A → Oracle.Move := fun u => ⟨0,0,[],out u⟩
  obtain ⟨r,eq,parts,read⟩ := tail_round (m := moves) (w := width)
    (input := octets ∘ nonce) visible size short
  have gates_le : r.code.length ≤ backCost width depth base := by
    rw [eq]
    rw [bytes_length] at limit
    exact Nat.le_trans limit (Nat.add_le_add_right count _)
  refine ⟨clip (cap q.endpoint) r,Nat.le_trans (trim_size low gates_le parts) paid,?_⟩
  intro u
  have bound : (false :: true :: octets (nonce u)).length + r.code.length ≤ cap q.endpoint := by
    rw [List.length_cons,List.length_cons,Match.length32 _ (len u),cap]
    have := Nat.le_mul_of_pos_left q.endpoint (by omega : 0 < q.endpoint)
    omega
  exact (same_output (r := r) bound).2.2.trans (read u)

public theorem compile_hash (len : ∀ u, (nonce u).length = 32)
    (valid : ∀ u, Represents (nonce u) (fields u)) (test : HashCode q nonce fields) :
    ∃ p, Oracle.Eligible (q.limits 1) p ∧ ∀ u, TranscriptHash.Win (nonce u) p := by
  obtain ⟨low,first,client,server,paid,one,two,three⟩ := test
  obtain ⟨a,ac,ha⟩ := one.compile low len
  obtain ⟨b,bc,hb⟩ := two.compile low len
  obtain ⟨c,cc,hc⟩ := three.compile low len
  let p : Oracle.Player := ⟨[⟨a,TranscriptReplay.empty⟩],⟨b,c⟩⟩
  refine ⟨p,⟨Nat.le_refl _,?_⟩,?_⟩
  · change (a.size + TranscriptReplay.empty.size + 0) + (b.size + c.size) ≤ q.work
    have blank : TranscriptReplay.empty.size = 26 := by decide +kernel
    omega
  intro u
  have ok := valid u p
  simp only [p,Oracle.run,List.foldl_cons,List.foldl_nil,List.append_nil,Oracle.eval] at ok
  exact ok (ha u) (hb u) (hc u)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {w₁ w₂ w₃ d₁ d₂ d₃ b₁ b₂ b₃ : Nat}

public theorem hash_budget (cost : Adequate d plan en q)
    (fit : backCost w₁ d₁ b₁ + backCost w₂ d₂ b₂ + backCost w₃ d₃ b₃ +
      4 * (w₁ + w₂ + w₃) ≤ 5002351) :
    hashBill q w₁ d₁ b₁ + 26 + (hashBill q w₂ d₂ b₂ + hashBill q w₃ d₃ b₃) ≤ q.work := by
  have low : 2^24 ≤ q.endpoint := Nat.le_trans cost.traffic
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) cost.size.network))
  have sim := Nat.le_trans (Nat.mul_le_mul_left q.endpoint (Nat.succ_le_succ cost.depth))
    cost.simulation
  have line := Online.growth 10004737 1 65 (by decide +kernel) low
  have bound : (2*backCost w₁ d₁ b₁ + tailCount w₁) +
      ((2*backCost w₂ d₂ b₂ + tailCount w₂) + (2*backCost w₃ d₃ b₃ + tailCount w₃)) ≤
      10004759 := by
    unfold tailCount
    omega
  have prod := Nat.mul_le_mul_right (4*q.endpoint.log2+13) bound
  have more := Nat.mul_le_mul_right (4*q.endpoint.log2+13)
    ((Nat.le_log2 (by omega : q.endpoint ≠ 0)).mpr low)
  change 1 * ((10004737 + q.endpoint.log2) * (4*q.endpoint.log2+13) + 12) ≤ _ at line
  rw [Nat.add_mul] at line
  rw [Nat.add_mul,Nat.add_mul (2*backCost w₂ d₂ b₂ + tailCount w₂)] at prod
  rw [Nat.mul_comm q.endpoint] at sim
  unfold hashBill bill
  omega

/-- A single width-sensitive sufficient bound, including the three
length fields, the unused query half and all wire address charges. -/
public theorem HashCode.of_budget (cost : Adequate d plan en q)
    (fit : backCost w₁ d₁ b₁ + backCost w₂ d₂ b₂ + backCost w₃ d₃ b₃ +
      4 * (w₁ + w₂ + w₃) ≤ 5002351)
    (max : w₁ ≤ 65535 ∧ w₂ ≤ 65535 ∧ w₃ ≤ 65535)
    (lengths : ∀ u, (fields u).first.length ≤ w₁ ∧ (fields u).client.length ≤ w₂ ∧
      (fields u).server.length ≤ w₃)
    (first : Testable d₁ b₁ (octets ∘ nonce) (bytes w₁ (fun u => (fields u).first)))
    (client : Testable d₂ b₂ (octets ∘ nonce) (bytes w₂ (fun u => (fields u).client)))
    (server : Testable d₃ b₃ (octets ∘ nonce) (bytes w₃ (fun u => (fields u).server))) :
    HashCode q nonce fields := by
  have low : 2^24 ≤ q.endpoint := Nat.le_trans cost.traffic
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) cost.size.network))
  have room := Nat.le_mul_of_pos_left q.endpoint (by omega : 0 < q.endpoint)
  exact ⟨low,_,_,_,hash_budget cost fit,
    ⟨w₁,d₁,b₁,max.1,fun u => (lengths u).1,by omega,Nat.le_refl _,first⟩,
    ⟨w₂,d₂,b₂,max.2.1,fun u => (lengths u).2.1,by omega,Nat.le_refl _,client⟩,
    ⟨w₃,d₃,b₃,max.2.2,fun u => (lengths u).2.2,by omega,Nat.le_refl _,server⟩⟩

end TlsAuthentication.Foundations.Generator.Machine
