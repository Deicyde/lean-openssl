module

public import TlsAuthentication.Foundations.SessionCutGame
public import TlsAuthentication.Foundations.RecordingIndependent
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.OriginsSession
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all tls.Connection.State
import all tls.Messages.Session
import all tls.Records.Keys
import all Spec

/-!
# A record-only cut of the original session event

Two prefix-digest cases, exchange failure and a first unequal packet
cover every supported divergence. The last packet position is strictly
less than the actual seal count, at most sixteen. This is an event
bound on the original deployment law. Moving the traffic key to the
uniform game and constructing eligible players remain separate steps.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Channel

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {id : Nat} {d : Deployment Ω S} {en : Enrollment Ω}

/-- The exact failed replay test, with an actual reference service
seal list and an incoming ledger cut from the consumed BIO bytes. -/
@[expose] public def RecordHit (v : Observation) (last : State) (h : History) (id : Nat)
    (peer : ServerSend) (b c : Wire) : Prop :=
  let k := peer.beforeFinished.serverHandshakeSecret
  let keys := TrafficKeys.mk k 0
  ∃ (parts : List Bytes) (sent received : Ledger) (head raw clear packets : Bytes),
    Entry.output id (head ++ raw) ∈ h ∧
    Service.sealRecords k 0 parts = some raw ∧ parts.flatten = c.encryptedFlight ∧
    Framed raw sent ∧ Opens k 0 sent c.encryptedFlight ∧
    fed v = clear ++ packets ++ last.transport.input ∧ ClearRecords clear b.inboundClear ∧
    Framed packets received ∧ Opens k 0 received b.encryptedFlight ∧
    sent.length = parts.length ∧ parts.length ≤ maxSeals ∧
    Difference k.suite keys.key keys.iv parts sent received

public theorem NewRecord.hit (new : NewRecord v last (g.log a ω v) id b c peer)
    (honest : HonestServer g plan) (issued : Issued (g.log a ω v) id peer c) :
    RecordHit v last (g.log a ω v) id peer b c := by
  obtain ⟨head,raw,parts,output,size,made,eq⟩ := issued_seals honest a ω v issued
  obtain ⟨sent,frame,service,seals,len⟩ := sealed_packets (issued_suite honest a ω v issued) made
  rw [eq] at service
  obtain ⟨clear,packets,received,fed,plain,framed,client,_⟩ := new.client
  exact ⟨parts,sent,received,head,raw,clear,packets,output,made,eq,frame,service,
    fed,plain,framed,client,len,size,seals,bounded_difference new.same new.changed client service⟩

/-- No separate limit on the client's number of records is needed for
the position of the first deviation in the accepted packet ledger. -/
public theorem RecordHit.bounded {h : History} (hit : RecordHit v last h id peer b c) :
    let k := peer.beforeFinished.serverHandshakeSecret
    ∃ (n : Nat) (packet : Bytes), n < 16 ∧
      authenticated k.suite (TrafficKeys.mk k 0).key (TrafficKeys.mk k 0).iv n packet ∧
      ∃ (sent received : Ledger) (raw clear packets : Bytes),
        Framed raw sent ∧ Opens k 0 sent c.encryptedFlight ∧
        fed v = clear ++ packets ++ last.transport.input ∧
        Framed packets received ∧ Opens k 0 received b.encryptedFlight ∧
        firstDifference received sent = some (n,packet) ∧ (n,packet) ∉ sent := by
  obtain ⟨_,sent,received,_,raw,clear,packets,_,_,_,frame,service,feed,_,framed,client,len,size,
    _,n,packet,test,lt,fresh,auth⟩ := hit
  rw [len] at lt
  exact ⟨n,packet,Nat.lt_of_lt_of_le lt size,auth,sent,received,raw,clear,packets,
    frame,service,feed,framed,client,test,fresh⟩

@[expose] public def Event (g : Game Ω S A) (plan : ServicePlan S) (r : Recorder)
    (a : A) (ω : Ω) : Prop :=
  ∃ v, execute (spec g.address) (g.sample a ω).input = .done v ∧
    (Call.connect, Result.ret 1) ∈ v.log ∧ Fresh (g.publicInput ω) (g.log a ω v) ∧
    ∃ last t b w, Captured r g.address (g.sample a ω) v last t b w ∧ b.Binds w ∧
    (g.publicInput ω).Allows (g.publicInput ω).cfg.host w.key ∧
    ∃ op peer c, Signed (g.log a ω v) op peer c ∧ op.key = w.key ∧ op.sid < plan.slots ∧
      (PrefixHit b w peer c ∨ ExchangeFailed t (g.server.ephemeral (g.initial ω) op.sid) ∨
        RecordHit v last (g.log a ω v) op.sid peer b c)

public theorem cover (honest : HonestServer g plan) (records : g.RecordFaithful r)
    (hw : g.law.support ω) (hit : g.AtFlight r a Divergence ω) :
    Event g plan r a ω := by
  obtain ⟨v,done,connected,fresh,last,t,b,w,cap,diff⟩ := hit
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (g.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr connected
  have bio := records a ω v sent last t b w hw done world cap
  obtain ⟨op,peer,c,signed,key,lt,cases⟩ := classify honest cap bio diff
  exact ⟨v,done,connected,fresh,last,t,b,w,cap,diff.1,diff.2.1,op,peer,c,signed,key,lt,
    cases.imp_right (fun rest => rest.imp_right (fun new => new.hit honest signed.issued))⟩

public theorem event_bound (honest : HonestServer d.game plan)
    (coins : IndependentCoins d plan en) (rec : Recording d r) (a : d.Attacker) :
    d.law.probability (d.game.AtFlight r a fun p h last b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ Prior h w ∧ ¬ UniquePeer p h last w b) ≤
    d.law.probability (Event d.game plan r a) +
      ((plan.slots : Rat) * plan.slots) / ((256 : Rat)^32) := by
  refine Rat.le_trans (split_session honest coins r a) (Rat.add_le_add_right.mpr ?_)
  have le := d.law.probability_le_add (P := d.game.AtFlight r a Divergence)
    (Q := Event d.game plan r a) (Bad := fun _ => False)
    (fun _ hw _ => cover honest rec.records hw)
  rwa [d.law.probability_false,Rat.add_zero] at le

end TlsAuthentication.Foundations.Origins.SessionCut
