module

public import TlsAuthentication.Foundations.ShareCasesPosition
public import TlsAuthentication.Foundations.Enrollment
import all TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Foundations.OriginsRandom
import all TlsAuthentication.Foundations.OriginsSession
import all TlsAuthentication.Foundations.SessionGeneralExchange
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Foundations.CaptureWire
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
# The exchange failure charge on negotiated ideal replays

The public enrollment profile fixes the sequence of initial key-share
groups. Negotiation, the retry decision, the selected group and the server
slot are all permitted to depend on the complete sample.
-/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder Channel Generator

variable {Ω Ξ S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {law : Law Ξ} {project : Ξ → Ω} {tape : Ξ → Bytes} {size : Nat}
  {l : Limits} {fail dist : Rat} {q : Resources}
  {t u : Trace} {cfg : Config} {b : Wire} {s : Session} {sh : ServerHello}
  {peer : ServerSend} {server ideal : Bytes}

public theorem negotiated_failure (neg : b.Negotiated cfg t s u)
    (sized : ∀ z ∈ events t, Sized z) (front : payload (events t) <+: ideal)
    (encoded : b.serverHello.body.items = Codec.encode sh)
    (right : ServerSelection server peer sh) (same : peer.beforeFinished.offer = s.offer)
    (different : peer.beforeFinished.sharedSecret ≠ s.sharedSecret) :
    ∃ j, j ≤ cfg.keyShareGroups.length ∧ ∃ g ∈ supportedGroups,
      let off := 64 + start cfg.keyShareGroups j
      off + clientWidth g ≤ ideal.length ∧
      exchange g (((ideal.drop off).take (clientWidth g)) ++
        (server.drop 32).take (serverWidth g)) = none := by
  obtain ⟨hello,initial,hellos,accepted,_,req⟩ := neg
  have agree : s.offer = initial.offer ∧ s.sharedSecret = initial.sharedSecret := by
    split at req
    · subst s; exact ⟨rfl,rfl⟩
    · obtain ⟨_,rfl⟩ := request_recorded req
      exact ⟨rfl,rfl⟩
  rw [agree.1,Signatures.initial_offer accepted] at same
  rw [agree.2] at different
  obtain ⟨entry,client,key,parsed,found,ok⟩ := read_share accepted encoded
  obtain ⟨_,entry',client',reply,hg,selected,computed⟩ := right
  have eq := Option.some.inj (reply.symm.trans parsed)
  subst entry'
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
  refine ⟨j,lt,entry.group,hg,?_⟩
  dsimp only
  rw [left,← len]
  constructor
  · simp only [List.length_append]; omega
  · rw [List.append_assoc,List.append_assoc,List.drop_left, List.take_left' width]
    unfold exchange
    rw [List.take_left' width,List.drop_left' width,generated]
    simp only [Option.bind_eq_bind,Option.bind_some,computed,ok,ite_eq_right different.symm]

/-- The trace may include later certificate draws. The receipt list is
existential and only the replies before the selected share are used. -/
@[expose] public def Mismatch (d : Deployment Ω S) (plan : ServicePlan S)
    (project : Ξ → Ω) (tape : Ξ → Bytes) (x : Ξ) : Prop :=
  ∃ i, i < plan.slots ∧ ∃ (t : Trace) (rs : List Receipt),
    volume rs ≤ (tape x).length ∧ events t = (replay (tape x) rs).map Receipt.event ∧
    ∃ b : Wire, ∃ s u sh peer,
      b.Negotiated (d.publicInput (project x)).cfg t s u ∧
      b.serverHello.body.items = Codec.encode sh ∧
      ServerSelection (d.server.ephemeral (d.initial (project x)) i) peer sh ∧
      peer.beforeFinished.offer = s.offer ∧ peer.beforeFinished.sharedSecret ≠ s.sharedSecret

public theorem mismatch_bound (joint : Generator.Product d.law law project tape size)
    (coins : IndependentCoins d plan en) (fixed : RandomizedEnrollment d en)
    (adequate : Adequate d plan en q) (game : ExtractedKey l fail dist) (nn : 0 ≤ fail) :
    law.probability (Mismatch d plan project tape) ≤
      (plan.slots : Rat) * (((q.shares + 1 : Nat) : Rat) * (fail + fail)) := by
  obtain ⟨profile,eq⟩ := fixed.profile
  refine Rat.le_trans (event_le law ?_) (any_bound joint coins game nn (q.shares + 1)
    (fun j _ => 64 + start profile.keyShareGroups j))
  rintro x hx ⟨i,lt,t,rs,fit,replies,b,s,u,sh,peer,neg,encoded,right,same,different⟩
  have sized : ∀ z ∈ events t, Sized z := by rw [replies]; exact replay_sized fit
  obtain ⟨j,le,g,hg,space,failure⟩ :=
    negotiated_failure neg sized (replay_front replies) encoded right same different
  have hw := marginal_support joint x hx
  have groups : (d.publicInput (project x)).cfg.keyShareGroups = profile.keyShareGroups :=
    congrArg EnrollmentProfile.keyShareGroups (eq _ hw)
  refine ⟨i,lt,j,Nat.lt_succ_of_le (Nat.le_trans le (adequate.shares _ hw)),g,hg,?_⟩
  rw [groups,joint.1.1 x hx] at space
  rw [groups] at failure
  exact ⟨space,failure⟩

/-- Specialize to the common product of the session games. The same split
of the original exchange budget is available for every reserve length. -/
public theorem product_bound {epsilon : Rat} (env : Conditional.Environment d plan en q)
    (secure : KeyExchangeSecurity (q.limits 0) epsilon) :
    ∃ failure distinguish, 0 ≤ failure ∧ 0 ≤ distinguish ∧ failure + distinguish ≤ epsilon ∧
      ExtractedKey (q.limits 0) failure distinguish ∧
      ∀ n, (SessionProduct.law d.law q n).probability
        (Mismatch d plan SessionProduct.project Generator.tape) ≤
        (plan.slots : Rat) * (((q.shares + 1 : Nat) : Rat) * (failure + failure)) := by
  obtain ⟨f,g,hf,hg,budget,game⟩ := secure
  refine ⟨f,g,hf,hg,budget,game,fun n => ?_⟩
  exact mismatch_bound (SessionProduct.product d.law q n (Nat.le_trans (by decide) env.cost.draws))
    env.coins env.enrollment env.cost game hf

/-- The original three-way classification, using the precise exchange
event when the recorded replies are an ideal replay. The equality on
replies is explicit, since the generator switch still has to supply it. -/
public theorem replay_cases {x : Ξ} {rs : List Receipt} {r : Recorder} {a : d.Attacker}
    {v : Observation} {last : Spec.TlsConn.State} {w : Flight}
    (honest : HonestServer d.game plan)
    (cap : Captured r d.address (d.game.sample a (project x)) v last t b w)
    (different : Divergence (d.game.publicInput (project x))
      (d.game.log a (project x) v) last b w)
    (fit : volume rs ≤ (tape x).length) (aligned : events t = (replay (tape x) rs).map Receipt.event) :
    ∃ op peer c, Signed (d.game.log a (project x) v) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      (DigestEvent b w peer c ∨ Mismatch d plan project tape x ∨ ChangedFinished w peer) := by
  obtain ⟨op,peer,c,signed,key,cases⟩ := session_cases honest cap different
  have lt := (issued_random honest a (project x) v signed.issued).1
  refine ⟨op,peer,c,signed,key,lt,?_⟩
  rcases cases with digest | ⟨_,_,retry⟩ | ⟨common,_,_,_,bad | ⟨_,_,digest | changed⟩⟩
  · exact .inl (.inl digest)
  · exact .inl (.inr (.inl retry))
  · obtain ⟨_,sh,enc,_,server⟩ := issued_selection honest a (project x) v signed.issued
    have bodies := congrArg (fun m : Handshake => m.body.items) common.server
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
    exact .inr (.inl ⟨op.sid,lt,t,rs,fit,aligned,b,_,_,sh,peer,neg,bodies.trans enc,server,
      (common.negotiation honest cap signed).1,bad⟩)
  · exact .inl (.inr (.inr digest))
  · exact .inr (.inr changed)

end TlsAuthentication.Foundations.Origins.ShareCases
