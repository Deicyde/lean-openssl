module

public import TlsAuthentication.Foundations.OfferSelected
public import TlsAuthentication.Foundations.GenExecReady
public import TlsAuthentication.Foundations.GenExecBoth
public import TlsAuthentication.Foundations.GenExecNegotiated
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

/-! # Identifying the selected exchange across a fresh-share retry

For a full match the ideal tape includes the second builder's private
requests. This closes the fresh-share alternative of selected_offer
on those observations with the same negotiated session and service slot.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Spec.Tlsext Spec.Tlsext.Presentation Origins Channel

public theorem selected_both {ys : List Reply} {t : Trace} {b : Wire} {k : Nat}
    {x : SessionProduct.Draw Ω} (hx : (SessionProduct.law d.law q k).support x)
    {a : d.Attacker}
    {v : Observation} {last : Spec.TlsConn.State} {w : Flight}
    (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (within : ¬ Meter.Overrun d q.draws a u)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done v)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) v last t b w)
    (different : Divergence (d.game.publicInput u)
      (d.game.log a u v) last b w)
    (fresh : NewShare (d.publicInput u).cfg b t)
    (pref : xs ++ ys <+: replies t)
    (extra : ys.map Prod.fst = retrySchedule (d.publicInput u).cfg)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (matchInput : ReplayInput.Same (both d plan en u xs ys)
      (Probe.aux d plan en (SessionProduct.project x) ++
        masked (extended (d.publicInput (SessionProduct.project x)).cfg) n (tape x))) :
    ∃ op peer c, Signed (d.game.log a u v) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      (DigestEvent b w peer c ∨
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
    · exact .inr (.inl bad)
    obtain ⟨_,sh,enc,_,server⟩ := issued_selection honest a u v signed.issued
    have bodies := congrArg (fun m : Handshake => m.body.items) common.server
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
    obtain ⟨trace,slice,draws⟩ := negotiated_full neg fresh pref demand extra
    obtain ⟨pub,tapes,equal⟩ := decode_both env hu hv demand extra matchInput
    have fit := blocks_fit env hu within done cap pref
    rw [volume_both demand extra,pub,← len] at fit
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
    · refine .inr (.inr ⟨changed,sh,bodies.trans enc,?_⟩)
      rw [same]
      exact ShareExact.selected env hx lt fit (draws.trans equal) slice
        (bodies.trans enc) server agree bad

end TlsAuthentication.Foundations.Generator.Machine
