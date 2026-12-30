module

public import TlsAuthentication.Foundations.SessionAttemptsConnect
public import TlsAuthentication.Foundations.SessionAttemptsOutput
import all TlsAuthentication.Foundations.SessionCutBound
import all TlsAuthentication.Experiment
import all TlsAuthentication.Foundations.SessionCutFlight
import all TlsAuthentication.Foundations.SessionCutLedger
import all TlsAuthentication.Foundations.AuthGeneralOpen
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Composition
import all tls.Connection.State
import all tls.Messages.Session
import all tls.Records.Keys
import all Spec

/-!
# Public stopping rule for the first changed packet

With the slot's sent stream fixed, take the first BIO write that completes
a different packet. Neither its return value nor any subsequent response
is needed to determine the packet. The same packet is authenticated on
every diverging record branch with this prefix and sent stream.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsrecord Channel

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {a : d.Attacker} {ω : Ω}
  {v : Observation} {last : State} {peer : ServerSend} {b c : Wire} {h : History} {id : Nat}
  {l : Limits} {sent : Ledger} {p : Nat × Bytes} {log : List (Call × Result)}

/-- Compare the complete public writes to the fixed slot's outgoing
ledger, with the client's actual sequence numbering. -/
@[expose] public def probe (l : Limits) (sent : Ledger) (log : List (Call × Result)) :
    Option (Nat × Bytes) :=
  firstDifference (scanPackets (l.work / 120) 0 (log.flatMap Recorder.fed)) sent

public theorem probe_append (found : probe l sent log = some p) (later : List (Call × Result)) :
    probe l sent (log ++ later) = some p := by
  unfold probe at found ⊢
  rw [List.flatMap_append]
  obtain ⟨more,eq⟩ := scan_prefix (l.work / 120) 0 (log.flatMap Recorder.fed)
    (later.flatMap Recorder.fed)
  rw [← eq]
  exact difference_append found more

private theorem first_write (prior : List (Call × Result)) (absent : probe l sent prior = none)
    (found : probe l sent (prior ++ log) = some p) :
    ∃ before bs r after, prior ++ log = before ++ (.bioWrite bs,r) :: after ∧
      probe l sent before = none ∧
      ∀ r' later, probe l sent (before ++ (.bioWrite bs,r') :: later) = some p := by
  induction log generalizing prior with
  | nil =>
    rw [List.append_nil,absent] at found
    contradiction
  | cons pair tail ih =>
    obtain ⟨q,r⟩ := pair
    rw [← List.singleton_append,← List.append_assoc] at found ⊢
    cases step : probe l sent (prior ++ [(q,r)]) with
    | none => exact ih _ step found
    | some packet =>
      obtain rfl := Option.some.inj ((probe_append step tail).symm.trans found)
      have changed : Recorder.fed (q,r) ≠ [] := by
        intro unchanged
        unfold probe at step absent
        rw [List.flatMap_append,List.flatMap_singleton,unchanged,List.append_nil,absent] at step
        contradiction
      cases q <;> try exact (changed rfl).elim
      rename_i bs
      refine ⟨prior,bs,r,tail,by rw [List.append_assoc,List.singleton_append],absent,?_⟩
      intro r' later
      rw [← List.singleton_append,← List.append_assoc]
      apply probe_append
      unfold probe at step ⊢
      rw [List.flatMap_append,List.flatMap_singleton] at step ⊢
      exact step

public theorem probe_first (found : probe l sent log = some p) :
    ∃ before bs r after, log = before ++ (.bioWrite bs,r) :: after ∧
      probe l sent before = none ∧
      ∀ r' later, probe l sent (before ++ (.bioWrite bs,r') :: later) = some p := by
  have empty : probe l sent [] = none := by
    unfold probe
    cases l.work / 120 <;> rfl
  exact first_write [] empty found

public theorem NewRecord.online
    (new : NewRecord v last (d.game.log a ω v) id b c peer)
    (honest : HonestServer d.game plan) (issued : Issued (d.game.log a ω v) id peer c)
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v) :
    let tx := outgoing id (d.game.log a ω v)
    let k := peer.beforeFinished.serverHandshakeSecret
    let keys := TrafficKeys.mk k 0
    ∃ parts : List Bytes, parts.flatten = c.encryptedFlight ∧ tx.length = parts.length ∧
      parts.length ≤ maxSeals ∧ SealedPackets k 0 parts tx ∧
      ∃ n packet, n < tx.length ∧ (n,packet) ∉ tx ∧
        authenticated k.suite keys.key keys.iv n packet ∧
        ∃ before bs r after, v.log = before ++ (.bioWrite bs,r) :: after ∧
          probe d.limits tx before = none ∧
          ∀ r' later, probe d.limits tx (before ++ (.bioWrite bs,r') :: later) =
            some (n,packet) := by
  obtain ⟨parts,eq,len,size,service,seals⟩ := issued_outgoing honest a ω v issued
  obtain ⟨clear,raw,rx,input,plain,fr,client,_⟩ := new.client
  obtain ⟨n,packet,first,lt,fresh,auth⟩ :=
    bounded_difference new.same new.changed client service
  refine ⟨parts,eq,len,size,seals,n,packet,lt,fresh,auth,probe_first ?_⟩
  change firstDifference (candidates d.limits v) _ = _
  have cap : (fed v).length ≤ d.limits.work / 24 := observed_feed_capacity d a ω done
  rw [input,List.length_append] at cap
  have read := scan_flight (fuel := d.limits.work / 120) plain fr client (by omega)
  have pre : rx <+: candidates d.limits v := by
    unfold candidates
    rw [input,← read]
    exact scan_prefix _ _ _ _
  obtain ⟨suffix,tail⟩ := pre
  rw [← tail]
  exact difference_append first suffix

/-- On the original law and observation, divergence outside the two
prefix-digest or exchange alternatives gives one public packet selection.
The selector needs the outgoing stream of the designated service slot.
It need not know any decrypted client state or a future BIO result. -/
public theorem cover_online {r : Recorder} (honest : HonestServer d.game plan)
    (records : d.game.RecordFaithful r) (hw : d.law.support ω)
    (hit : d.game.AtFlight r a Divergence ω) :
    ∃ v, Composition.execute (spec d.address) (d.game.sample a ω).input = .done v ∧
      (Call.connect, Result.ret 1) ∈ v.log ∧ Fresh (d.publicInput ω) (d.game.log a ω v) ∧
      ∃ last t b w, Captured r d.address (d.game.sample a ω) v last t b w ∧ b.Binds w ∧
      (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key ∧
      ∃ op peer c, Signed (d.game.log a ω v) op peer c ∧ op.key = w.key ∧ op.sid < plan.slots ∧
        (PrefixHit b w peer c ∨ ExchangeFailed t (d.server.ephemeral (d.initial ω) op.sid) ∨
         let tx := outgoing op.sid (d.game.log a ω v)
         let k := peer.beforeFinished.serverHandshakeSecret
         let keys := TrafficKeys.mk k 0
         ∃ parts : List Bytes, parts.flatten = c.encryptedFlight ∧ tx.length = parts.length ∧
           parts.length ≤ maxSeals ∧ SealedPackets k 0 parts tx ∧
           ∃ n packet, n < tx.length ∧ (n,packet) ∉ tx ∧
             authenticated k.suite keys.key keys.iv n packet ∧
             ∃ before bs reply after, v.log = before ++ (.bioWrite bs,reply) :: after ∧
               probe d.limits tx before = none ∧
               ∀ r' later, probe d.limits tx (before ++ (.bioWrite bs,r') :: later) =
                 some (n,packet)) := by
  obtain ⟨v,done,connected,fresh,last,t,b,w,cap,diff⟩ := hit
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr connected
  have bio := records a ω v sent last t b w hw done world cap
  obtain ⟨op,peer,c,signed,key,lt,cases⟩ := classify honest cap bio diff
  exact ⟨v,done,connected,fresh,last,t,b,w,cap,diff.1,diff.2.1,op,peer,c,signed,key,lt,
    cases.imp_right (fun rest => rest.imp_right (fun new => new.online honest signed.issued done))⟩

end TlsAuthentication.Foundations.Origins.SessionCut
