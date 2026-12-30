module

public import TlsAuthentication.Foundations.SessionAttemptsScan
import all TlsAuthentication.Foundations.AuthGeneralOpen
import all TlsAuthentication.Foundations.SessionCutBound
import all TlsAuthentication.Foundations.SessionCutLedger
import all TlsAuthentication.Foundations.SessionCutFlight
import all TlsAuthentication.Foundations.Channel
import all tls.Records.Keys
import all tls.Records.Protection
import all tls.Wire
import all Spec

/-!
# The first differing record is observable before the end of the stream

The parser operates on every byte supplied by the adversary. No private
client state, keys, accepted plaintext or guessed handshake boundary enter
the readout. Sequence numbers refer to the actual protected stream.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsrecord Channel

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {u : Ω}
  {v : Observation} {last : State} {peer : ServerSend} {b c : Wire} {h : History} {id : Nat}
  {k : Secret} {seq fuel : Nat} {raw msgs : Bytes} {sent received : Ledger}

private theorem enough (kind : ContentType) (v : UInt16) (body more : Bytes) :
    (plain kind v body ++ more).length = 5 + body.length + more.length := by
  rw [List.length_append,plain,List.length_append]
  rfl

/-- Exact equality on the protected portion. In particular an alert
consumes its own sequence number while a CCS does not. -/
public theorem scan_opened (fr : Framed raw received) (op : Opens k seq received msgs)
    (space : raw.length / 5 ≤ fuel) : scanPackets fuel seq raw = received := by
  induction fr generalizing seq msgs fuel with
  | nil => cases fuel <;> rfl
  | @ccs more log tail ih =>
    rw [enough] at space
    cases fuel with
    | zero => omega
    | succ n =>
      rw [scanPackets,next_plain _ _ _ _ (by decide)]
      exact ih op (by omega)
  | @record more log n packet tail ih =>
    cases op with
    | @record _ _ rest inner _ small iv opened kind openTail =>
      obtain ⟨⟨version,bytes,rfl,size⟩,_⟩ := Authority.Stream.packet opened
      rw [enough] at space
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [scanPackets,next_plain _ _ _ _ size,beq_self_eq_true]
        exact congrArg (List.cons _) (ih openTail (by omega))

private theorem scan_clear (fr : ClearRecords raw msgs) (more : Bytes)
    (space : (raw ++ more).length / 5 ≤ fuel) :
    ∃ n, more.length / 5 ≤ n ∧ scanPackets fuel seq (raw ++ more) = scanPackets n seq more := by
  induction fr generalizing fuel with
  | nil => exact ⟨fuel,space,rfl⟩
  | @handshake ver body tail out size rest ih =>
    rw [List.append_assoc,enough] at space
    cases fuel with
    | zero => omega
    | succ n =>
      rw [List.append_assoc,scanPackets,next_plain _ _ _ _ size]
      exact ih (fuel := n) (by omega)
  | @other kind ver body tail out allowed size rest ih =>
    rw [List.append_assoc,enough] at space
    cases fuel with
    | zero => omega
    | succ n =>
      rw [List.append_assoc,scanPackets,next_plain _ _ _ _ size]
      rcases allowed with rfl | rfl <;> exact ih (fuel := n) (by omega)

public theorem scan_flight {clear plainMsgs : Bytes} (preludeOK : ClearRecords clear plainMsgs)
    (fr : Framed raw received) (op : Opens k seq received msgs)
    (space : (clear ++ raw).length / 5 ≤ fuel) :
    scanPackets fuel seq (clear ++ raw) = received := by
  obtain ⟨n,room,eq⟩ := scan_clear (seq := seq) preludeOK raw space
  exact eq.trans (scan_opened fr op room)

public theorem difference_append {p : Nat × Bytes}
    (found : firstDifference received sent = some p) (more : Ledger) :
    firstDifference (received ++ more) sent = some p := by
  induction received generalizing sent with
  | nil => cases found
  | cons x xs ih =>
    cases sent with
    | nil => exact found
    | cons y ys =>
      rw [firstDifference] at found
      rw [List.cons_append,firstDifference]
      split at found
      · rename_i same
        rw [ite_eq_left same]
        exact ih found
      · rename_i diff
        rw [ite_eq_right diff]
        exact found

/-- Scan the publicly supplied bytes, including any unread suffix. -/
@[expose] public def candidates (l : Limits) (v : Observation) : Ledger :=
  scanPackets (l.work / 120) 0 (fed v)

public theorem observed_candidates {i : Implementation}
    (done : Composition.execute i (d.game.sample a u).input = .done v) :
    (candidates d.limits v).length ≤ d.limits.work / 120 ∧
      (candidates d.limits v).length < attempts d.limits := by
  have cap : (fed v).length ≤ d.limits.work / 24 := observed_feed_capacity d a u done
  have bounded := scan_charge (d.limits.work / 120) 0 (fed v)
  unfold candidates attempts
  omega

public theorem RecordHit.observable (hit : RecordHit v last h id peer b c)
    {i : Implementation} (done : Composition.execute i (d.game.sample a u).input = .done v) :
    let k := peer.beforeFinished.serverHandshakeSecret
    let keys := TrafficKeys.mk k 0
    ∃ (parts : List Bytes) (sent : Ledger) (head raw : Bytes),
      Entry.output id (head ++ raw) ∈ h ∧ Service.sealRecords k 0 parts = some raw ∧
      parts.flatten = c.encryptedFlight ∧ sent.length = parts.length ∧ parts.length ≤ maxSeals ∧
      Difference k.suite keys.key keys.iv parts sent (candidates d.limits v) := by
  obtain ⟨parts,tx,rx,head,wire,clear,packets,output,made,eq,_,_,input,plain,fr,op,len,size,
    seals,n,packet,found,lt,miss,auth⟩ := hit
  have cap : (fed v).length ≤ d.limits.work / 24 := observed_feed_capacity d a u done
  rw [input,List.length_append] at cap
  have read := scan_flight (fuel := d.limits.work / 120) plain fr op (by omega)
  have pre : rx <+: candidates d.limits v := by
    unfold candidates
    rw [input,← read]
    exact scan_prefix _ _ _ _
  obtain ⟨rest,tail⟩ := pre
  refine ⟨parts,tx,head,wire,output,made,eq,len,size,seals,n,packet,?_,lt,miss,auth⟩
  rw [← tail]
  exact difference_append found rest

end TlsAuthentication.Foundations.Origins.SessionCut
