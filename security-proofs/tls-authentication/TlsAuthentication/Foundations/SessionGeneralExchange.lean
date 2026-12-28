module

public import TlsAuthentication.Foundations.SessionGeneralDraws
import all TlsAuthentication.Foundations.SessionGeneralDraws
import all tls.Config
import all TlsAuthentication.Foundations.OriginsRandom
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.ClientComp
import all tls.KeySchedule
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# The game exchange on the original client and service draws

The input to the two-sided exchange game is identified from the trace
and the initial slot tape, including on retries. Success of each endpoint
is already known. A mismatch of the resulting secrets forces the game's
explicit failure outcome on that very sample.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t u : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing} {cfg : Config}
  {hello : Hello} {s : Session} {sh : ServerHello}

open Channel

@[expose] public def ClientSelection (t : Trace) (s : Session) (sh : ServerHello) : Prop :=
  ∃ entry client key coins, serverShare sh = some entry ∧
    (offeredShares s.offer).find? (fun k => k.group == entry.group) = some client ∧
    ShareDraws t entry.group coins ∧ coins.length = clientWidth entry.group ∧
    clientExchange entry.group coins = some (client.key_exchange.items,key) ∧
    PrivateKey.sharedSecret key entry.key_exchange.items = some s.sharedSecret

private theorem read_selection {m : Incoming}
    (origin : KeyOrigin t hello)
    (ok : Runs (readServerHello hello m) u s u) (encoded : m.body.items = Codec.encode sh) :
    ClientSelection t s sh := by
  obtain ⟨entry,client,key,server,found,accepted⟩ := read_share ok encoded
  have gen := origin.2 (client,key) (List.mem_of_find?_eq_some found)
  have test := List.find?_some found
  have group : client.group = entry.group := eq_of_beq test
  obtain ⟨coins,draws,len,computed⟩ := gen.draws
  dsimp only at draws len computed
  rw [group] at draws len computed
  refine ⟨entry,client,key,coins,server,?_,draws,len,computed,accepted⟩
  rw [Signatures.initial_offer ok,origin.1,List.find?_map]
  exact congrArg (Option.map Prod.fst) found

public theorem client_selection (h : b.Negotiated cfg t s u)
    (encoded : b.serverHello.body.items = Codec.encode sh) :
    ClientSelection t s sh := by
  obtain ⟨client,initial,hellos,accepted,_,req⟩ := h
  have got := read_selection (effective_keys hellos) accepted encoded
  split at req
  · subst s; exact got
  · obtain ⟨_,rfl⟩ := request_recorded req
    exact got

@[expose] public def ExchangeFailed (t : Trace) (tape : Bytes) : Prop :=
  tape.length = 96 ∧ ∃ group ∈ supportedGroups, ∃ coins,
    ShareDraws t group coins ∧ coins.length = clientWidth group ∧
    let input := coins ++ (tape.drop 32).take (serverWidth group)
    input.length = clientWidth group + serverWidth group ∧ exchange group input = none

public theorem exchange_failed {tape : Bytes}
    (left : ClientSelection t s sh) (right : ServerSelection tape peer sh)
    (same : peer.beforeFinished.offer = s.offer)
    (different : peer.beforeFinished.sharedSecret ≠ s.sharedSecret) :
    ExchangeFailed t tape := by
  obtain ⟨entry,client,key,coins,parsed,selected,draws,width,generated,accepted⟩ := left
  obtain ⟨length,entry',client',server,group,found,computed⟩ := right
  have eq := Option.some.inj (server.symm.trans parsed)
  subst entry'
  rw [same] at found
  have eq := Option.some.inj (found.symm.trans selected)
  subst client'
  refine ⟨length,entry.group,group,coins,draws,width,?_,?_⟩
  · rw [List.length_append,List.length_take,List.length_drop,length,width]
    unfold serverWidth
    split <;> rfl
  · unfold exchange
    have take (xs : Bytes) : (coins ++ xs).take (clientWidth entry.group) = coins := by
      rw [← width,List.take_left]
    have drop (xs : Bytes) : (coins ++ xs).drop (clientWidth entry.group) = xs := by
      rw [← width,List.drop_left]
    rw [take,drop,generated]
    simp only [Option.bind_eq_bind,Option.bind_some,computed,accepted,ite_eq_right different.symm]

public theorem CommonMessages.exchange_failed (common : CommonMessages b c)
    (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (signed : Signed (g.log a ω v) op peer c)
    (different : peer.beforeFinished.sharedSecret ≠ w.signedSession.sharedSecret) :
    ExchangeFailed t (g.server.ephemeral (g.initial ω) op.sid) := by
  obtain ⟨_,sh,enc,_,server⟩ := issued_selection honest a ω v signed.issued
  have bodies := congrArg (fun m : Handshake => m.body.items) common.server
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
  have client := client_selection neg (bodies.trans enc)
  exact Origins.exchange_failed client server (common.negotiation honest cap signed).1 different

/-- The digest case includes the initial messages on retry, the signed
cut, and the cut checked by Finished. -/
@[expose] public def DigestEvent (b : Wire) (w : Flight) (peer : ServerSend) (c : Wire) : Prop :=
  DigestHit b (b.throughCertificate w.before.suite) (c.throughCertificate peer.beforeFinished.suite) ∨
    DigestHit b (Wire.bytes b.clientHello) (Wire.bytes c.clientHello) ∨
    DigestHit b w.signedSession.transcript peer.beforeFinished.transcript

/-- A split into the three concrete event types on the original execution.
The sampled exchange tape belongs to the very slot that signed. -/
public theorem session_game_cases (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (different : Divergence (g.publicInput ω) (g.log a ω v) last b w) :
    ∃ op peer c, Signed (g.log a ω v) op peer c ∧ op.key = w.key ∧ op.sid < plan.slots ∧
      (DigestEvent b w peer c ∨ ExchangeFailed t (g.server.ephemeral (g.initial ω) op.sid) ∨
        ChangedFinished w peer) := by
  obtain ⟨op,peer,c,signed,key,cases⟩ := session_cases honest cap different
  refine ⟨op,peer,c,signed,key,(issued_random honest a ω v signed.issued).1,?_⟩
  rcases cases with digest | ⟨_,_,retry⟩ | ⟨common,_,_,_,exchange | ⟨_,_,digest | changed⟩⟩
  · exact .inl (.inl digest)
  · exact .inl (.inr (.inl retry))
  · exact .inr (.inl (common.exchange_failed honest cap signed exchange))
  · exact .inl (.inr (.inr digest))
  · exact .inr (.inr changed)

/-- Only tests of actual cryptographic computations on the recorded
execution. No reference to divergence, matching or uniqueness is needed. -/
@[expose] public def SessionEvent (g : Game Ω S A) (plan : ServicePlan S) (r : Recorder)
    (a : A) (ω : Ω) : Prop :=
  ∃ v, execute (spec g.address) (g.sample a ω).input = .done v ∧
    (Call.connect, Result.ret 1) ∈ v.log ∧ Fresh (g.publicInput ω) (g.log a ω v) ∧
    ∃ last t b w, Captured r g.address (g.sample a ω) v last t b w ∧ b.Binds w ∧
    (g.publicInput ω).Allows (g.publicInput ω).cfg.host w.key ∧
    ∃ op peer c, Signed (g.log a ω v) op peer c ∧ op.key = w.key ∧ op.sid < plan.slots ∧
      (DigestEvent b w peer c ∨ ExchangeFailed t (g.server.ephemeral (g.initial ω) op.sid) ∨
        ChangedFinished w peer)

public theorem session_event_bound {d : Deployment Ω S} {en : Enrollment Ω}
    (honest : HonestServer d.game plan) (coins : IndependentCoins d plan en)
    (r : Recorder) (a : d.Attacker) :
    d.law.probability (d.game.AtFlight r a fun p h last b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ Prior h w ∧ ¬ UniquePeer p h last w b) ≤
    d.law.probability (SessionEvent d.game plan r a) +
      ((plan.slots : Rat) * plan.slots) / ((256 : Rat)^32) := by
  refine Rat.le_trans (split_session honest coins r a) (Rat.add_le_add_right.mpr ?_)
  have le := d.law.probability_le_add (P := d.game.AtFlight r a Divergence)
    (Q := SessionEvent d.game plan r a) (Bad := fun _ => False)
    (fun _ _ _ ⟨v,done,connected,fresh,last,t,b,w,cap,diff⟩ =>
      ⟨v,done,connected,fresh,last,t,b,w,cap,diff.1,diff.2.1,session_game_cases honest cap diff⟩)
  rwa [d.law.probability_false,Rat.add_zero] at le

end TlsAuthentication.Foundations.Origins
