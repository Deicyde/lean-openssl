module

public import TlsAuthentication.Foundations.SessionAttemptsDecision
public import TlsAuthentication.Foundations.SignOnlineLast
public import TlsAuthentication.Foundations.SessionCutGame
public import TlsAuthentication.Foundations.CopyMove
import all TlsAuthentication.Foundations.Channel
import all tls.Wire

/-!
# All seal requests in the independent traffic-key experiment

After fixing the message fragments independently of the traffic key,
there is one literal query per fragment. The construction charges every
bit, including unused fields. It works for every possible server flight
that seals successfully, with no assumptions on the output ciphertexts.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Circuit Spec.TlsConn Spec.Tlsext Spec.Tls13 Oracle Channel SessionBridge

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {s : Suite} {key iv : Bytes}
  {n : Nat} {parts : List Bytes} {sent : Ledger}

@[expose] public def message (body : Bytes) : Move :=
  ⟨0,0,(request ContentType.handshake body 0).take 16390,[]⟩

@[expose] public def query (body : Bytes) : Instruction := CopyMove.instruction 0 (message body)

@[expose] public def player (parts : List Bytes) (last : Instruction) : Player :=
  ⟨parts.map query,last⟩

@[expose] public def replies (sent : Ledger) : Bits :=
  sent.flatMap fun entry => true :: octets entry.2

private theorem bill (parts : List Bytes) :
    ((parts.map query).map Instruction.size).sum ≤ 509000*parts.length := by
  induction parts with
  | nil => simp
  | cons body rest ih =>
    have h := CopyMove.size_le 0 (message body)
    simp only [message,List.length_take,List.length_nil] at h
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold query at *
    unfold message at *
    omega

public theorem eligible (cost : Adequate d plan en q) (small : parts.length ≤ maxSeals)
    {last : Instruction} (room : last.size ≤ 64*q.endpoint) :
    Eligible q.records (player parts last) := by
  have floor := cost.traffic
  have net := cost.size.network
  have le := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ cost.depth)) cost.simulation
  have sum := bill parts
  constructor
  · simpa only [Resources.records,Resources.limits,player,List.length_map] using small
  · unfold maxSeals at small
    simp only [Resources.records,Resources.limits,player]
    omega

private theorem fits {body packet : Bytes} (ok : sealPacket s key iv n
    (request ContentType.handshake body 0) = some packet) :
    (request ContentType.handshake body 0).length ≤ 16390 := by
  unfold sealPacket at ok
  split at ok
  · split at ok
    · rename_i h
      exact h.2.2
    · contradiction
  · contradiction

public theorem asks (seals : SealedUsing s key iv n parts sent) (past : Bits) :
    Asks past (parts.map query) parts sent (past ++ replies sent) := by
  induction seals generalizing past with
  | nil => rw [replies,List.flatMap_nil,List.append_nil]; exact .nil
  | @cons i body raw rest tx ok tail ih =>
    simp only [List.map_cons,replies,List.flatMap_cons,← List.append_assoc]
    refine .cons ?_ (ih _)
    rw [query,CopyMove.eval _ _ (by decide : 0 < 8) (by decide : 0 < 2^0)]
    exact List.take_of_length_le (fits ok)

public theorem answers (seals : SealedUsing s key iv 0 parts sent)
    {last : Instruction} {received : Ledger}
    (found : firstDifference received sent =
      some ((eval last (replies sent)).index, (eval last (replies sent)).left)) :
    Answers (player parts last) parts sent received := by
  exact ⟨replies sent,asks seals [],found⟩

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
