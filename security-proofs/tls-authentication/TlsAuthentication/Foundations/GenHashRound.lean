module

public import TlsAuthentication.Foundations.GenHashQuestion
public import TlsAuthentication.Foundations.GenHashCopy
import all TlsAuthentication.Foundations.GeneratorMatchWire
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.Oracle

/-! # A query with no logic gates

The first ClientHello uses only constants and the challenge bits.
Output addresses, the payload and both instruction halves still cost
work. The two later transcripts get separate computation budgets.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}
open Origins (SignedOmission)
open Dictionary (Hit)
open Origins.TranscriptReplay (ObservedFields)
variable {z : Ω × Bytes} {part : Partition Ω} {side : Bool} {seed : Bytes}
  {seen : Bytes → Fields → Prop}

open Signatures.Order BitsTest
variable {A : Type} {key head : A → Bytes} {fields : A → Fields}

public theorem question_round (low : 2^24 ≤ q.endpoint)
    (len : ∀ x, (key x).length = 32) (short : ∀ x, (head x).length ≤ 16384)
    (same : ∃ pre post : Bytes, ∀ x, head x = pre ++ key x ++ post) :
    ∃ r : Round, r.code = [] ∧ r.size ≤ hashBill q 16384 0 0 ∧
      ∀ u, Oracle.payload (gates (octets (key u)) r.code) r = head u := by
  let moves : A → Oracle.Move := fun u => ⟨0,0,[],head u⟩
  obtain ⟨r,eq,parts,read⟩ := tail_round (m := moves) (w := 16384) (input := octets ∘ key)
    (copy_visible _ len same) short (by decide)
  have zero : r.code.length ≤ backCost 16384 0 0 := by rw [eq]; exact Nat.zero_le _
  refine ⟨clip (cap q.endpoint) r,?_,trim_size low zero parts,?_⟩
  · simp [clip,eq,clean]
  intro u
  have bound : (false :: true :: octets (key u)).length + r.code.length ≤ cap q.endpoint := by
    rw [List.length_cons,List.length_cons,Match.length32 _ (len u),cap,eq,List.length_nil]
    have := Nat.le_mul_of_pos_left q.endpoint (by omega : 0 < q.endpoint)
    omega
  exact (same_output (r := r) bound).2.2.trans (read u)

@[expose] public def FinalWrites (q : Resources) (key : A → Bytes) (fields : A → Fields) :=
  ∃ client server, hashBill q 16384 0 0 + 26 + (client + server) ≤ q.work ∧
    HashPart q key (fun u => (fields u).client) client ∧
    HashPart q key (fun u => (fields u).server) server

public theorem query_game (low : 2^24 ≤ q.endpoint)
    (len : ∀ u, (key u).length = 32) (valid : ∀ u, Represents (key u) (fields u))
    (first : ∃ r : Round, r.code = [] ∧ r.size ≤ hashBill q 16384 0 0 ∧
      ∀ u, Oracle.payload (gates (octets (key u)) r.code) r = (fields u).first)
    (last : FinalWrites q key fields) :
    ∃ p, Oracle.Eligible (q.limits 1) p ∧ ∀ u, TranscriptHash.Win (key u) p := by
  obtain ⟨a,_,ac,ha⟩ := first
  obtain ⟨_,_,paid,two,three⟩ := last
  obtain ⟨b,bc,hb⟩ := two.compile low len
  obtain ⟨c,cc,hc⟩ := three.compile low len
  let p : Oracle.Player := ⟨[⟨a,Origins.TranscriptReplay.empty⟩],⟨b,c⟩⟩
  refine ⟨p,⟨Nat.le_refl _,?_⟩,?_⟩
  · change (a.size + Origins.TranscriptReplay.empty.size + 0) + (b.size + c.size) ≤ q.work
    have blank : Origins.TranscriptReplay.empty.size = 26 := by decide +kernel
    omega
  intro u
  have ok := valid u p
  simp only [p,Oracle.run,List.foldl_cons,List.foldl_nil,List.append_nil,Oracle.eval] at ok
  exact ok (ha u) (hb u) (hc u)


public theorem FinalWrites.of_budget {wc ws dc ds bc bs : Nat}
    (cost : Adequate d plan en q)
    (fit : backCost wc dc bc + backCost ws ds bs + 4 * (wc + ws) ≤ 4936815)
    (max : wc ≤ 65535 ∧ ws ≤ 65535)
    (lengths : ∀ u, (fields u).client.length ≤ wc ∧ (fields u).server.length ≤ ws)
    (client : Testable dc bc (octets ∘ key) (bytes wc (fun u => (fields u).client)))
    (server : Testable ds bs (octets ∘ key) (bytes ws (fun u => (fields u).server))) :
    FinalWrites q key fields := by
  have low := cost.traffic
  have net := cost.size.network
  have room := Nat.le_mul_of_pos_left q.endpoint (by omega : 0 < q.endpoint)
  have total : backCost 16384 0 0 + backCost wc dc bc + backCost ws ds bs +
      4 * (16384 + wc + ws) ≤ 5002351 := by
    rw [show backCost 16384 0 0 = 0 from rfl]
    omega
  exact ⟨_,_,hash_budget cost total,⟨wc,dc,bc,max.1,fun u => (lengths u).1,
    by omega,Nat.le_refl _,client⟩,⟨ws,ds,bs,max.2,fun u => (lengths u).2,
    by omega,Nat.le_refl _,server⟩⟩

end TlsAuthentication.Foundations.Generator.Machine
