module

public import TlsAuthentication.Foundations.GenExecJoined
import all TlsAuthentication.Foundations.GenExecSession
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-! # Removing reproducible retry draws from the residual event

The first case requires an actual mismatch of the full input on a
positioned host. Even there, the initial replies still agree. If the
two blocks match, selection uses the actual negotiated key share.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}
open Origins (sessionCost)
open Origins.ShareCases (Mismatch)
open Origins.SessionProduct (law Draw project)
open ServiceMass (Required)
open Signatures.Order.BitsTest (Difficult difficult_iff)
variable {k : Nat} {x : Draw Ω} {g : Rng}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query
open Origins (Divergence ChangedFinished DigestEvent Signed)

@[expose] public def Residue (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) : Prop :=
  ∃ u xs right view last t b w,
    d.law.support u ∧ ServiceMass.Required d q a u ∧
    Provided d plan en q (project x) (tape x) right ∧
    ReplayInput.Same (Generator.sent d plan en u xs) right ∧
    Composition.execute (spec d.address) (d.game.sample a u).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w ∧
    Divergence (d.game.publicInput u) (d.game.log a u view) last b w ∧
    xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput u).cfg ∧
    ∃ op peer c, Signed (d.game.log a u view) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      ((NewShare (d.publicInput u).cfg b t ∧
         ∃ ys, xs ++ ys <+: replies t ∧ ys.map Prod.fst = retrySchedule (d.publicInput u).cfg ∧
           ¬ TwoBlocks d en a u xs ys ∧ ¬ LocalDraws d u (xs ++ ys) ∧
           ∃ v g, d.law.support v ∧ Positioned d en a u v ∧ Started d v g ∧
             data d plan en q v g ≠ both d plan en u xs ys) ∨
        (ChangedFinished w peer ∧ Paired d q x op.sid b w peer))

public theorem classify_both (env : Conditional.Environment d plan en q)
    (hx : (law d.law q k).support x) (hit : Joined d plan en q a x) :
    Mismatch d plan project tape x ∨
      Linked d plan en q a (Digest d q a) (project x) (tape x) ∨ Residue d plan en q a x := by
  obtain ⟨rng,_,setup,⟨u,v,g,hu,req,hv,align,start,rfl⟩,same⟩ := hit
  obtain ⟨xs,off⟩ := offered_hit (T := Divergence) req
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
  · obtain ⟨ys,pref,extra⟩ := fresh_block cap pre demand fresh
    by_cases equal : data d plan en q v g = both d plan en u xs ys
    · rw [equal] at same
      obtain ⟨op',peer',c',signed',key',lt',actual⟩ :=
        selected_both (n := released d (project x) st (extended (d.publicInput (project x)).cfg))
          hx env hu within done cap div fresh pref extra demand same
      rcases actual with digest | mismatch | changed
      · exact .inl (hashHit digest)
      · contradiction
      exact .inr ⟨u,xs,right,view,last,t,b,w,hu,req,input,front,done,cap,div,
        pre,demand,op',peer',c',signed',key',lt',.inr changed⟩
    have missing : ¬ TwoBlocks d en a u xs ys := fun ok =>
      equal (all_data env hu hv align start demand extra (blocks_fit env hu within done cap pref) ok)
    exact .inr ⟨u,xs,right,view,last,t,b,w,hu,req,input,front,done,cap,div,pre,demand,
      op,peer,c,signed,key,lt,.inl ⟨fresh,ys,pref,extra,missing,
        fun localRun => missing (ready env hu original localRun),v,g,hv,align,start,equal⟩⟩
  · contradiction
  exact .inr ⟨u,xs,right,view,last,t,b,w,hu,req,input,front,done,cap,div,pre,demand,
    op,peer,c,signed,key,lt,.inr changed⟩

end TlsAuthentication.Foundations.Generator.Machine
