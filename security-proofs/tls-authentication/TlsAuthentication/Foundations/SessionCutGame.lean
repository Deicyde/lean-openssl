module

public import TlsAuthentication.Foundations.SessionCutLedger
public import TlsAuthentication.Foundations.Challenge
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle
import all tls.Records.Keys
import all tls.KeySchedule
import all tls.Wire

/-!
# Matching the chronological service ledger to the integrity game

The player has to compute each public request from the replies so far.
Its last move names the first different packet. A description chosen
after observing a key is not an independent challenge player.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Spec.TlsConn Spec.Tlsext Spec.Tls13 Oracle Channel SessionBridge

attribute [local irreducible] sealPacket

/-- The first component of each query requests the actual fragment
and its original record header. Both directions of the conversation
are determined up to the final move. -/
public inductive Asks : Circuit.Bits → List Instruction → List Bytes → Ledger → Circuit.Bits → Prop where
  | nil {past} : Asks past [] [] [] past
  | cons {past final u us body parts n packet sent}
      (ask : (eval u past).left = request ContentType.handshake body 0)
      (tail : Asks (past ++ (true :: Circuit.octets packet)) us parts sent final) :
      Asks past (u :: us) (body :: parts) ((n,packet) :: sent) final

@[expose] public def Answers (p : Player) (parts : List Bytes) (sent received : Ledger) : Prop :=
  ∃ final, Asks [] p.queries parts sent final ∧
    firstDifference received sent = some ((eval p.final final).index, (eval p.final final).left)

variable {k : Secret} {seq : Nat} {parts : List Bytes} {received sent : Ledger}
  {past final : Circuit.Bits} {us : List Instruction} {p : Player} {b c : Wire}

private theorem execute {suite : Suite} {key iv : Bytes} (seals : SealedUsing suite key iv seq parts sent)
    (asks : Asks past us parts sent final) (prior : Ledger) :
    let step := sealStep suite key iv none
    us.foldl (fun (st, bits) u =>
      let (next, reply) := step st (eval u bits)
      (next, bits ++ reply)) (⟨seq,prior⟩,past) =
      (⟨seq + parts.length,sent.reverse ++ prior⟩, final) := by
  induction seals generalizing past us prior with
  | nil => cases asks; rfl
  | @cons n body packet parts sent sealedOk tail ih =>
    cases asks with
    | @cons _ _ u _ _ _ _ _ _ ask next =>
      have moved : sealStep suite key iv none
          ⟨n,prior⟩ (eval u past) =
          (⟨n+1,(n,packet) :: prior⟩,true :: Circuit.octets packet) := by
        simp only [sealStep,Option.isNone_none,Bool.true_or,reduceCtorEq,↓reduceIte,ask,sealedOk]
      dsimp only
      rw [List.foldl_cons,moved]
      dsimp only
      rw [ih next, List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show n + 1 + parts.length = n + (parts.length + 1) by omega]

/-- This definition uses the key and IV bytes directly so the same
condition makes sense after replacing the schedule by uniform blocks. -/
@[expose] public def Difference (s : Suite) (key iv : Bytes) (parts : List Bytes)
    (sent received : Ledger) : Prop :=
  SealedUsing s key iv 0 parts sent ∧
    ∃ (n : Nat) (packet : Bytes), firstDifference received sent = some (n,packet) ∧
      n < sent.length ∧ (n,packet) ∉ sent ∧ authenticated s key iv n packet

@[expose] public def Test (s : Suite) (p : Player) (tape : Bytes) : Prop :=
  ∃ (parts : List Bytes) (sent received : Ledger),
    Difference s (tape.take s.keyLen) (tape.drop s.keyLen) parts sent received ∧
      Answers p parts sent received

public theorem actual_test (seals : SealedPackets k 0 parts sent)
    (client : Opens k 0 received b.encryptedFlight) (service : Opens k 0 sent c.encryptedFlight)
    (same : CommonMessages b c) (changed : b.signature.toHandshake ≠ c.signature.toHandshake)
    (out : Answers p parts sent received) :
    Test k.suite p ((TrafficKeys.mk k 0).key ++ (TrafficKeys.mk k 0).iv) := by
  have len : (TrafficKeys.mk k 0).key.length = k.suite.keyLen := by
    rw [TrafficKeys.key, Vector.length_toList]
  unfold Test
  rw [List.take_left' len,List.drop_left' len]
  exact ⟨parts,sent,received,⟨seals,bounded_difference same changed client service⟩,out⟩

/-- A terminal player answering the first difference wins directly.
No privacy switch or Finished query occurs in this implication. -/
public theorem forgery {s : Suite} {tape : Bytes} (hit : Test s p tape) :
    recordForgery s p tape := by
  obtain ⟨ps,tx,rx,⟨seals,n,packet,diff,_,fresh,auth⟩,bits,asks,answer⟩ := hit
  have pair := Option.some.inj (answer.symm.trans diff)
  unfold recordForgery run
  dsimp only
  have played := execute seals asks []
  dsimp only at played
  rw [played]
  dsimp only
  rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2,List.append_nil]
  exact ⟨fun h => fresh (List.mem_reverse.mp h),auth⟩

public theorem test_bound {Ω : Type} {law : Law Ω} {q : Resources} {s : Suite} {ε : Rat}
    (ch : Oracle.Challenge law q.records (s.keyLen + s.ivLen)) (offer : Offered s)
    (record : RecordSecurity q.records ε) :
    law.probability (ch.event (Test s)) ≤ ε := by
  obtain ⟨privacy,integrity,nn,_,cost,game⟩ := record
  have le : integrity ≤ ε := Rat.le_trans
    (by simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := integrity)).mpr nn) cost
  refine Rat.le_trans (ch.bound _ ?_) le
  intro player ok
  refine Rat.le_trans ?_ (game s offer law _ ch.uniform player ok).2
  have go := law.probability_le_add (P := fun x => Test s player (ch.tape x))
    (Q := fun x => recordForgery s player (ch.tape x)) (Bad := fun _ => False) (by
      exact fun _ _ _ h => forgery h)
  rwa [law.probability_false, Rat.add_zero] at go

end TlsAuthentication.Foundations.Origins.SessionCut
