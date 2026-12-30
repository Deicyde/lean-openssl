module

public import TlsAuthentication.Foundations.GenMeterCase
import all TlsAuthentication.Foundations.GenExecSession
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.OfferSelected
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Random
import all tls.Wire
import all tls.Wire.Presentation
import all HostComp
import all Partial

/-!
# Selecting from observations that include the actual fresh retry

A real test input includes a supported offered prefix. For a retry
requiring a fresh share it must also reproduce the corresponding draw
replies. This property applies to the particular bits compared with
the ideal input. Other host grids need not reproduce those replies.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (Mismatch)
open Origins.SessionProduct (law Draw project)
open ServiceMass (Required)
open Origins (Divergence ChangedFinished DigestEvent Signed)
open Signatures.Order.BitsTest (Difficult)
open Spec.Tlsext Spec.Tlsext.Presentation

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {k : Nat} {x : Draw Ω} {bits : Bits}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query Channel.exchange

@[expose] public def CompleteData (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (_q : Resources) (a : d.Attacker) (u : Ω) (xs : List Reply) (bits : Bits) : Prop :=
  ∀ view last t b w,
    Composition.execute (spec d.address) (d.game.sample a u).input = .done view →
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w →
    xs.map event <+: t → NewShare (d.publicInput u).cfg b t →
    ∃ ys, xs ++ ys <+: replies t ∧ ys.map Prod.fst = retrySchedule (d.publicInput u).cfg ∧
      bits = both d plan en u xs ys

@[expose] public def FullLive (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (bits : Bits) : Prop :=
  ∃ u v g xs, d.law.support u ∧ Required d q a u ∧ d.law.support v ∧ Positioned d en a u v ∧
    Started d v g ∧ bits = data d plan en q v g ∧ Offered d q a u xs ∧
    CompleteData d plan en q a u xs bits

@[expose] public def FullJoined (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) : Prop :=
  ∃ g left, Started d (project x) g ∧ FullLive d plan en q a left ∧
    ReplayInput.Same left (replacement d plan en q (project x) g (tape x))

public abbrev FullRow (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (k : Nat) :=
  {z : Bits × Bool // (FullLive d plan en q a z.1 ∧ z.2 = true) ∨
    ∃ x g, (law d.law q k).support x ∧ Started d (project x) g ∧
      z.1 = replacement d plan en q (project x) g (tape x) ∧
      ¬ FullJoined d plan en q a x ∧ z.2 = false}

@[expose] public def FullHard (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (k depth base : Nat) :=
  Difficult depth base (fun r : FullRow d plan en q a k => r.val.1)
    [⟨fun _ => True,fun r => r.val.2⟩]

public theorem FullLive.live (hit : FullLive d plan en q a bits) : Live d plan en q a bits := by
  obtain ⟨u,v,g,_,hu,req,hv,align,start,eq,_⟩ := hit
  exact ⟨u,v,g,hu,req,hv,align,start,eq⟩

public theorem FullJoined.joined (hit : FullJoined d plan en q a x) :
    Joined d plan en q a x := by
  obtain ⟨g,left,start,live,same⟩ := hit
  exact ⟨g,left,start,live.live,same⟩

/-- The selected exchange is the one for the actual negotiated share,
including when a retry introduced the selected group. -/
@[expose] public def Resolved (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) : Prop :=
  ∃ u xs right view last t b w,
    d.law.support u ∧ Required d q a u ∧
    Provided d plan en q (project x) (tape x) right ∧
    ReplayInput.Same (Generator.sent d plan en u xs) right ∧
    Composition.execute (spec d.address) (d.game.sample a u).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w ∧
    Divergence (d.game.publicInput u) (d.game.log a u view) last b w ∧
    xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput u).cfg ∧
    ∃ op peer c, Signed (d.game.log a u view) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      ChangedFinished w peer ∧ Paired d q x op.sid b w peer

public theorem Resolved.residue (hit : Resolved d plan en q a x) :
    Residue d plan en q a x := by
  obtain ⟨u,xs,right,view,last,t,b,w,hu,req,given,same,done,cap,div,pre,demand,
    op,peer,c,signed,key,lt,changed⟩ := hit
  exact ⟨u,xs,right,view,last,t,b,w,hu,req,given,same,done,cap,div,pre,demand,
    op,peer,c,signed,key,lt,.inr changed⟩

public theorem classify_full (env : Conditional.Environment d plan en q)
    (hx : (law d.law q k).support x) (hit : FullJoined d plan en q a x) :
    Mismatch d plan project tape x ∨
      Linked d plan en q a (Digest d q a) (project x) (tape x) ∨ Resolved d plan en q a x := by
  obtain ⟨rng,_,setup,⟨u,v,g,xs,hu,req,hv,align,start,rfl,off,full⟩,same⟩ := hit
  obtain ⟨tail,head⟩ := head_data env hu hv align off start
  have original := off
  obtain ⟨within,view,last,t,b,w,done,cap,pre,demand⟩ := off
  have div := required_capture req done cap
  have hw := ((Origins.SessionProduct.support _ _ _ x).mp hx).1
  have first := same
  rw [head] at first
  let st : Generator.State := {rng := rng,ideal := List.replicate q.draws 0}
  let n := released d (project x) st (schedule (d.publicInput (project x)).cfg)
  let right := supplied d plan en (project x) n (tape x)
  have front : ReplayInput.Same (Generator.sent d plan en u xs) right :=
    front_same env hu hw demand st first
  have input : Provided d plan en q (project x) (tape x) right := ⟨rng,setup,rfl⟩
  by_cases bad : Mismatch d plan project tape x
  · exact .inl bad
  right
  have hashHit {peer : ServerSend} {c : Wire} (digest : DigestEvent b w peer c) :
      Machine.Linked d plan en q a (Digest d q a) (project x) (tape x) := by
    refine ⟨_,right,⟨u,xs,hu,⟨req,?_⟩,original,rfl⟩,input,front⟩
    rcases digest with one | two | three
    · exact ⟨view,last,t,b,w,_,_,done,cap,one⟩
    · exact ⟨view,last,t,b,w,_,_,done,cap,two⟩
    exact ⟨view,last,t,b,w,_,_,done,cap,three⟩
  obtain ⟨op,peer,c,signed,key,lt,part⟩ :=
    selected_offer hx env hu within done cap div pre demand front
  rcases part with digest | fresh | mismatch | changed
  · exact .inl (hashHit digest)
  · obtain ⟨ys,pref,extra,equal⟩ := full view last t b w done cap pre fresh
    rw [equal] at same
    obtain ⟨op',peer',c',signed',key',lt',actual⟩ :=
      selected_both (n := released d (project x) st (extended (d.publicInput (project x)).cfg))
        hx env hu within done cap div fresh pref extra demand same
    rcases actual with digest | mismatch | changed
    · exact .inl (hashHit digest)
    · contradiction
    exact .inr ⟨u,xs,right,view,last,t,b,w,hu,req,input,front,done,cap,div,
      pre,demand,op',peer',c',signed',key',lt',changed⟩
  · contradiction
  exact .inr ⟨u,xs,right,view,last,t,b,w,hu,req,input,front,done,cap,div,pre,demand,
    op,peer,c,signed,key,lt,changed⟩

public theorem locate_full (env : Conditional.Environment d plan en q)
    {groups : List NamedGroup} (fixed : FixedGroups d groups)
    (hx : (law d.law q k).support x) (joined : FullJoined d plan en q a x)
    (resolved : Resolved d plan en q a x)
    (noMismatch : ¬ Mismatch d plan project tape x)
    (noLinked : ¬ Linked d plan en q a (Digest d q a) (project x) (tape x)) :
    ∃ i, i < plan.slots ∧ ∃ j, j < q.shares+1 ∧ ∃ group ∈ supportedGroups,
      ∃ s, Channel.Offered s ∧ Active d plan en q a i (offset groups j) group s x := by
  have remaining : FinalCases d plan en q a x := ⟨resolved.residue,noMismatch,noLinked⟩
  obtain ⟨u,xs,right,view,last,t,b,w,hu,req,given,same,done,cap,div,pre,demand,
    op,peer,c,signed,key,lt,changed,paired⟩ := resolved
  obtain ⟨sh,body,j,hj,entry,client,parsed,supported,find,space,computed⟩ := paired
  have hv := ((Origins.SessionProduct.support d.law q k x).mp hx).1
  rw [fixed _ hv] at space computed
  refine ⟨op.sid,lt,j,Nat.lt_succ_of_le hj,entry.group,supported,peer.beforeFinished.suite,
    Origins.issued_suite env.server a u view signed.issued,space,_,_,_,joined.joined,remaining,computed,?_⟩
  exact ⟨u,xs,right,view,last,t,b,w,op,peer,c,hu,req,given,same,done,cap,div,pre,demand,
    signed,key,rfl,changed,rfl,rfl,sh,body,client,entry,parsed,rfl,find,rfl,rfl⟩

end TlsAuthentication.Foundations.Generator.Machine
