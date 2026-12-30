module

public import TlsAuthentication.Foundations.SessionSealLength
import all TlsAuthentication.Foundations.SessionCutGame
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.SignWireRead
import all TlsAuthentication.Foundations.Oracle
import all TlsAuthentication.Foundations.Channel

/-!
# A charged record test on all replies from an arbitrary fixed flight

A single circuit can read the ciphertexts, run a full endpoint program,
and choose both the sequence number and a variable-length packet. The
oracle state contains the same ledger in reverse order. No party needs
a decryption query or a guessed location of the first difference.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Circuit Spec.TlsConn Spec.Tlsext Spec.Tls13 Oracle Channel
open Signatures.Order Signatures.Order.Online Signatures.Order.Registers

variable {Ω S Ξ : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {s : Suite} {key iv coins : Bytes}
  {parts : List Bytes} {sent : Ledger} {ε : Rat}

public structure Selector (q : Resources) where
  stage : Round
  price : stage.size ≤ q.endpoint
  pins : List Nat
  fields : Outputs q

@[expose] public def Selector.choose (t : Selector q) (sent : Ledger) : Nat × Bytes :=
  let registers := gates (Authority.Exact.tape t.pins (replies sent)) t.stage.code
  (readNat registers t.fields.index,payload registers (t.fields.source t.stage))

@[expose] public def Selector.out (t : Selector q) : Output ⟨q.endpoint,0,0⟩ q :=
  ⟨t.stage,t.price,t.fields,t.pins⟩

@[expose] public def Selector.last (t : Selector q) : Instruction := ⟨t.out.result,blank⟩

public theorem Selector.eligible (t : Selector q) (cost : Adequate d plan en q)
    (small : parts.length ≤ maxSeals) :
    Eligible q.records (player parts t.last) := by
  have net := cost.size.network
  have low := cost.traffic
  have paid := t.out.charge (by omega) (Nat.le_refl _)
  have empty : blank.size = 26 := by decide +kernel
  apply Batch.eligible cost small
  change t.out.result.size + blank.size ≤ 64*q.endpoint
  omega

public theorem Selector.correct (t : Selector q) (cost : Adequate d plan en q)
    (offer : Offered s) (small : parts.length ≤ maxSeals)
    (seals : SealedUsing s key iv 0 parts sent) :
    let m := eval t.last (replies sent)
    (m.index,m.left) = t.choose sent := by
  have net := cost.size.network
  have low := cost.traffic
  have size := (reply_length offer seals).1
  unfold maxSeals at small
  have ok : (replies sent).length ≤ q.endpoint*q.endpoint := by
    have h := Nat.mul_le_mul (by omega : 2^24 ≤ q.endpoint) (by omega : 2^24 ≤ q.endpoint)
    omega
  simp only [last,out,Output.result,eval,Registers.payload_eq]
  simp only [Outputs.compile,Registers.read_eq,clip_read _ _ ok,choose]

@[expose] public def Selected (s : Suite) (parts : List Bytes) (t : Selector q) (coins : Bytes) :=
  let key := coins.take s.keyLen
  let iv := coins.drop s.keyLen
  ∃ sent, SealedUsing s key iv 0 parts sent ∧ t.choose sent ∉ sent ∧
    authenticated s key iv (t.choose sent).1 (t.choose sent).2

public theorem selected_win (cost : Adequate d plan en q) (offer : Offered s)
    (small : parts.length ≤ maxSeals) {t : Selector q} (yes : Selected s parts t coins) :
    recordForgery s (player parts t.last) coins := by
  obtain ⟨sent,seals,fresh,verified⟩ := yes
  have played := SessionCut.execute seals (asks seals []) []
  have pair := t.correct cost offer small seals
  simp only [List.nil_append,List.append_nil] at played
  unfold recordForgery Oracle.run
  dsimp only [player]
  rw [played]
  dsimp only
  rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2]
  exact ⟨fun h => fresh (List.mem_reverse.mp h),verified⟩

public theorem probability (cost : Adequate d plan en q) (offer : Offered s)
    (record : RecordSecurity q.records ε) {law : Law Ξ} {tape : Ξ → Bytes}
    (uniform : Uniform law tape (s.keyLen+s.ivLen)) (small : parts.length ≤ maxSeals)
    (t : Selector q) :
    law.probability (fun x => Selected s parts t (tape x)) ≤ ε := by
  obtain ⟨privacy,integrity,nn,_,total,game⟩ := record
  have le : integrity ≤ ε := Rat.le_trans
    (by simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := integrity)).mpr nn) total
  refine Rat.le_trans ?_ (Rat.le_trans
    (game s offer law tape uniform _ (t.eligible cost small)).2 le)
  apply Origins.event_le
  exact fun _ _ hit => selected_win cost offer small hit


/-- One charge for the whole independent family, even if the plaintext
fragments, the terminal program and every register address vary together. -/
public theorem independent {A : Type} (cost : Adequate d plan en q) (offer : Offered s)
    (record : RecordSecurity q.records ε) {law : Law Ξ} {tape : Ξ → Bytes}
    (uniform : Uniform law tape (s.keyLen+s.ivLen)) (choice : Ξ → A)
    (joint : ∀ a b, law.probability (fun u => choice u = a ∧ tape u = b) =
      law.probability (fun u => choice u = a) * law.probability (fun u => tape u = b))
    (flight : A → List Bytes) (small : ∀ a, (flight a).length ≤ maxSeals)
    (selectors : A → Selector q) :
    law.probability (fun u => Selected s (flight (choice u)) (selectors (choice u)) (tape u)) ≤ ε := by
  refine law.selection_bound_of_joint choice tape _
    (fun a u => Selected s (flight a) (selectors a) (tape u)) ε (fun _ _ h => h)
    (fun a => probability cost offer record uniform (small a) _) joint ?_
  intro _ _ _ _ _ eq
  rw [eq]

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
