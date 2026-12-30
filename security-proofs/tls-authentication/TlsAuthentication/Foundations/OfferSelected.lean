module

public import TlsAuthentication.Foundations.OfferNegotiation
public import TlsAuthentication.Foundations.ShareExactSelected
import all TlsAuthentication.Foundations.Channel
import all tls.Wire.Presentation
import all tls.Messages.KeyExchange
import all TlsAuthentication.Foundations.OfferRead
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.OriginsRandom
import all TlsAuthentication.Foundations.OriginsSession
import all TlsAuthentication.Foundations.ShareCasesNegotiated
import all TlsAuthentication.Foundations.SessionGeneralExchange
import all TlsAuthentication.Foundations.SessionGeneralService
import all TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire

/-! # The selected ideal exchange for a changed Finished

The original execution and the product draw need only agree on the
generator test input. No equality of client host grids, later draws
or complete execution traces is used.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes}

open Spec.Tlsext Spec.Tlsext.Presentation Origins Channel

@[expose] public def Paired (d : Deployment Ω S) (q : Resources)
    (x : SessionProduct.Draw Ω) (i : Nat) (b : Wire) (w : Flight) (peer : ServerSend) :=
  ∃ sh : ServerHello, b.serverHello.body.items = Codec.encode sh ∧
    ∃ j, j ≤ q.shares ∧ ∃ entry client : KeyShareEntry,
      serverShare sh = some entry ∧ entry.group ∈ supportedGroups ∧
      (offeredShares w.before.offer).find? (fun k => k.group == entry.group) = some client ∧
      let off := 64 + ShareCases.start (d.publicInput (SessionProduct.project x)).cfg.keyShareGroups j
      off + clientWidth entry.group ≤ q.draws ∧
      exchange entry.group (ShareExact.input d i off entry.group x) =
        some (client.key_exchange.items,entry.key_exchange.items,peer.beforeFinished.sharedSecret)

public theorem selected_offer {t : Trace} {b : Wire} {k : Nat}
    {x : SessionProduct.Draw Ω} (hx : (SessionProduct.law d.law q k).support x)
    {a : d.Attacker}
    {v : Observation} {last : Spec.TlsConn.State} {w : Flight}
    (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (within : ¬ Meter.Overrun d q.draws a u)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done v)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) v last t b w)
    (different : Divergence (d.game.publicInput u)
      (d.game.log a u v) last b w)
    (pref : xs.map event <+: t) (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (matchInput : ReplayInput.Same (sent d plan en u xs) (supplied d plan en (SessionProduct.project x) n (tape x))) :
    ∃ op peer c, Signed (d.game.log a u v) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      (DigestEvent b w peer c ∨ NewShare (d.publicInput u).cfg b t ∨
       ShareCases.Mismatch d plan SessionProduct.project tape x ∨
       (ChangedFinished w peer ∧ Paired d q x op.sid b w peer)) := by
  have hv := ((SessionProduct.support d.law q k x).mp hx).1
  have len : (tape x).length = q.draws := (SessionProduct.product d.law q k
    (Nat.le_trans (by decide) env.cost.draws)).1.1 x hx
  have honest := env.server
  obtain ⟨op,peer,c,signed,key,cases⟩ := session_cases honest cap different
  have lt := (issued_random honest a u v signed.issued).1
  refine ⟨op,peer,c,signed,key,lt,?_⟩
  rcases cases with digest | ⟨_,_,retry⟩ | ⟨common,_,_,_,last⟩
  · exact .inl (.inl digest)
  · exact .inl (.inr (.inl retry))
  · by_cases bad : ShareCases.Mismatch d plan SessionProduct.project tape x
    · exact .inr (.inr (.inl bad))
    obtain ⟨_,sh,enc,_,server⟩ := issued_selection honest a u v signed.issued
    have bodies := congrArg (fun m : Handshake => m.body.items) common.server
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
    by_cases extra : NewShare (d.publicInput u).cfg b t
    · exact .inr (.inl extra)
    obtain ⟨trace,slice,draws⟩ := negotiated_prefix neg pref demand extra
    obtain ⟨pub,tapes,equal⟩ := decode_offer env hu hv demand matchInput
    have volumeEq : volume (offerRow 1 xs) = volume (schedule (d.publicInput (SessionProduct.project x)).cfg) := by
      rw [volume,volume,schedule,← pub,← demand,offerRow,List.map_map,List.map_map,List.map_map]
      rfl
    have fit := metered env hu within done cap pref
    rw [volumeEq,← len] at fit
    have row := (ReplayServer.fields env.coins hu hv tapes op.sid lt).1
    change ServerSelection (d.server.ephemeral (d.initial u) op.sid) peer sh at server
    rw [row] at server
    change b.Negotiated (d.publicInput u).cfg trace w.before [] at slice
    rw [pub] at slice
    have agree := (common.negotiation honest cap signed).1
    have same : peer.beforeFinished.sharedSecret = w.before.sharedSecret :=
      Classical.byContradiction fun different => bad ⟨op.sid,lt,trace,_,fit,draws.trans equal,
        b,_,_,sh,peer,slice,bodies.trans enc,server,agree,different⟩
    rcases last with wrong | ⟨_,_,digest | changed⟩
    · exact (wrong same).elim
    · exact .inl (.inr (.inr digest))
    · refine .inr (.inr (.inr ⟨changed,sh,bodies.trans enc,?_⟩))
      rw [same]
      exact ShareExact.selected env hx lt fit (draws.trans equal) slice
        (bodies.trans enc) server agree bad

end TlsAuthentication.Foundations.Generator
