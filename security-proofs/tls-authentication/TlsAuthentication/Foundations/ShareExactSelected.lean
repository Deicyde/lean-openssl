module

public import TlsAuthentication.Foundations.ShareExactSwitch
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Foundations.SessionGeneralService
import all TlsAuthentication.Targets.Client
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.ClientComp
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# The honest success transcript on the mixed challenge

Trace the exact selected client entry through both hello builders, then
identify the two emitted shares and the session's raw shared secret with
the result of the original exchange game. The non-mismatch condition is
the event already separated and charged in the session switch.
-/

namespace TlsAuthentication.Foundations.Origins.ShareExact
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder Channel Generator ShareCases

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {n i : Nat} {t u : Trace} {cfg : Config} {b : Wire}
  {s : Session} {sh : ServerHello} {peer : ServerSend} {server ideal : Bytes}

public theorem negotiated_exchange (neg : b.Negotiated cfg t s u)
    (sized : ∀ z ∈ events t, Sized z) (front : payload (events t) <+: ideal)
    (encoded : b.serverHello.body.items = Codec.encode sh)
    (right : ServerSelection server peer sh) (same : peer.beforeFinished.offer = s.offer)
    (equal : peer.beforeFinished.sharedSecret = s.sharedSecret) :
    ∃ j, j ≤ cfg.keyShareGroups.length ∧ ∃ entry client : KeyShareEntry,
      serverShare sh = some entry ∧ entry.group ∈ supportedGroups ∧
      (offeredShares s.offer).find? (fun k => k.group == entry.group) = some client ∧
      let g := entry.group
      let off := 64 + ShareCases.start cfg.keyShareGroups j
      off + clientWidth g ≤ ideal.length ∧
      exchange g (((ideal.drop off).take (clientWidth g)) ++
        (server.drop 32).take (serverWidth g)) =
        some (client.key_exchange.items,entry.key_exchange.items,s.sharedSecret) := by
  obtain ⟨hello,initial,hellos,accepted,_,req⟩ := neg
  have agree : s.offer = initial.offer ∧ s.sharedSecret = initial.sharedSecret := by
    split at req
    · subst s; exact ⟨rfl,rfl⟩
    · obtain ⟨_,rfl⟩ := request_recorded req
      exact ⟨rfl,rfl⟩
  have original := same
  rw [agree.1,Signatures.initial_offer accepted] at same
  rw [agree.2] at equal
  obtain ⟨entry,client,key,parsed,found,ok⟩ := read_share accepted encoded
  obtain ⟨_,entry',client',reply,hg,selected,computed⟩ := right
  have eq := Option.some.inj (reply.symm.trans parsed)
  subst entry'
  have chosen := selected
  rw [original] at chosen
  rw [same, (effective_keys hellos).1, List.find?_map] at selected
  have eq := Option.some.inj (selected.symm.trans (congrArg (Option.map Prod.fst) found))
  subst client'
  have test := List.find?_some found
  have group : client.group = entry.group := eq_of_beq test
  obtain ⟨j,lt,a,coins,tail,left,len,width,generated⟩ :=
    hello_position hellos sized (client,key) (List.mem_of_find?_eq_some found)
  dsimp only at width generated
  rw [group] at width generated
  obtain ⟨rest,rfl⟩ := front
  refine ⟨j,lt,entry,client,parsed,hg,chosen,?_⟩
  dsimp only
  rw [left,← len,agree.2]
  constructor
  · simp only [List.length_append]; omega
  · rw [List.append_assoc,List.append_assoc,List.drop_left, List.take_left' width]
    unfold exchange
    rw [List.take_left' width,List.drop_left' width,generated]
    simp only [Option.bind_eq_bind,Option.bind_some,computed,ok,equal]
    rfl


public theorem selected (env : Conditional.Environment d plan en q)
    {x : SessionProduct.Draw Ω} (hx : (SessionProduct.law d.law q n).support x)
    (lt : i < plan.slots) {rs : List Receipt} (fit : volume rs ≤ (tape x).length)
    (aligned : events t = (replay (tape x) rs).map Receipt.event)
    (neg : b.Negotiated (d.publicInput (SessionProduct.project x)).cfg t s u)
    (encoded : b.serverHello.body.items = Codec.encode sh)
    (right : ServerSelection (d.server.ephemeral (d.initial (SessionProduct.project x)) i) peer sh)
    (same : peer.beforeFinished.offer = s.offer)
    (good : ¬ Mismatch d plan SessionProduct.project tape x) :
    ∃ j, j ≤ q.shares ∧ ∃ entry client : KeyShareEntry,
      serverShare sh = some entry ∧ entry.group ∈ supportedGroups ∧
      (offeredShares s.offer).find? (fun k => k.group == entry.group) = some client ∧
      let off := 64 + ShareCases.start (d.publicInput (SessionProduct.project x)).cfg.keyShareGroups j
      off + clientWidth entry.group ≤ q.draws ∧
      exchange entry.group (input d i off entry.group x) =
        some (client.key_exchange.items,entry.key_exchange.items,s.sharedSecret) := by
  have equal : peer.beforeFinished.sharedSecret = s.sharedSecret := by
    apply Classical.byContradiction
    exact fun bad => good ⟨i,lt,t,rs,fit,aligned,b,s,u,sh,peer,neg,encoded,right,same,bad⟩
  have sized : ∀ z ∈ events t, Sized z := by rw [aligned]; exact replay_sized fit
  obtain ⟨j,le,entry,client,parsed,hg,chosen,space,out⟩ :=
    negotiated_exchange neg sized (replay_front aligned) encoded right same equal
  have hw := ((SessionProduct.support d.law q n x).mp hx).1
  have width : 32 ≤ q.draws := Nat.le_trans (by decide) env.cost.draws
  have len : (tape x).length = q.draws := (SessionProduct.product d.law q n width).1.1 x hx
  rw [len] at space
  exact ⟨j,Nat.le_trans le (env.cost.shares _ hw),entry,client,parsed,hg,chosen,space,out⟩

end TlsAuthentication.Foundations.Origins.ShareExact
