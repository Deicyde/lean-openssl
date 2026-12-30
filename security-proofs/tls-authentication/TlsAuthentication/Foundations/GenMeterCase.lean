module

public import TlsAuthentication.Foundations.GenMeterUnion
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.OfferSelected
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Wire
import all tls.Wire.Presentation

/-! # Identifying the slot, share position, group and suite

Use a common list of group positions across all supported enrollment
seeds. The slot, position, group and suite may be selected adaptively.
The successful exchange uses the actual server secret of the issuing
slot and the exact client and server shares in the negotiated offer.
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
open Spec.Tlsext Spec.Tls13
open Origins.ShareExact (Success)
variable {k i j off : Nat} {x : Draw Ω} {group : NamedGroup} {s : Suite} {f δ : Rat}

open Origins (ChangedFinished Divergence Signed)
open Spec.Tlsext.Presentation
attribute [local irreducible] Channel.exchange

@[expose] public def offset (groups : List NamedGroup) (j : Nat) :=
  64 + Origins.ShareCases.start groups j

/-- The accepted path, including its successful exchange and the
two different transcript digests that the Finished key authenticates. -/
@[expose] public def Selection (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (i off : Nat) (group : NamedGroup) (s : Suite)
    (x : Draw Ω) (client server raw : Bytes) : Prop :=
  Joined d plan en q a x ∧ FinalCases d plan en q a x ∧
  Channel.exchange group (Origins.ShareExact.input d i off group x) = some (client,server,raw) ∧
  ∃ u xs right view last t b w op peer c,
    d.law.support u ∧ Required d q a u ∧ Provided d plan en q (project x) (tape x) right ∧
    ReplayInput.Same (Generator.sent d plan en u xs) right ∧
    Composition.execute (spec d.address) (d.game.sample a u).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w ∧
    Divergence (d.game.publicInput u) (d.game.log a u view) last b w ∧
    xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput u).cfg ∧
    Signed (d.game.log a u view) op peer c ∧ op.key = w.key ∧ op.sid = i ∧
    ChangedFinished w peer ∧ peer.beforeFinished.suite = s ∧ peer.beforeFinished.sharedSecret = raw ∧
    ∃ sh : ServerHello, b.serverHello.body.items = Codec.encode sh ∧
      ∃ left right : KeyShareEntry, serverShare sh = some right ∧ right.group = group ∧
        (offeredShares w.before.offer).find? (fun k => k.group == group) = some left ∧
        left.key_exchange.items = client ∧ right.key_exchange.items = server

@[expose] public def Active (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (i off : Nat) (group : NamedGroup) (s : Suite) (x : Draw Ω) :=
  off + Channel.clientWidth group ≤ q.draws ∧
  ∃ client server raw, Selection d plan en q a i off group s x client server raw

@[expose] public def FixedGroups (d : Deployment Ω S) (groups : List NamedGroup) :=
  ∀ u, d.law.support u → (d.publicInput u).cfg.keyShareGroups = groups

public theorem groups_exist (env : Conditional.Environment d plan en q) :
    ∃ groups, FixedGroups d groups := by
  obtain ⟨profile,fixed⟩ := env.enrollment.profile
  exact ⟨profile.keyShareGroups,fun u hu => congrArg EnrollmentProfile.keyShareGroups (fixed u hu)⟩

/-- This condition is local to recorded prefixes. It is automatic for
profiles which already supply every advertised group. -/
@[expose] public def Reproducible (d : Deployment Ω S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) : Prop :=
  ∀ u, d.law.support u → ¬ Meter.Overrun d q.draws a u → ∀ view last t b w,
    Composition.execute (spec d.address) (d.game.sample a u).input = .done view →
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w →
    NewShare (d.publicInput u).cfg b t → ∀ xs ys, xs ++ ys <+: replies t →
    TwoBlocks d en a u xs ys ∨ LocalDraws d u (xs ++ ys)

public theorem all_groups
    (full : ∀ u, d.law.support u → (d.publicInput u).cfg.groups ⊆ (d.publicInput u).cfg.keyShareGroups) :
    Reproducible d en q a := by
  intro u hu _ _ _ _ _ _ _ _ fresh
  exact (no_new_share (full u hu) fresh).elim

public theorem locate (env : Conditional.Environment d plan en q)
    (ok : Reproducible d en q a) {groups : List NamedGroup} (fixed : FixedGroups d groups)
    (hx : (law d.law q k).support x) (joined : Joined d plan en q a x)
    (remaining : FinalCases d plan en q a x) :
    ∃ i, i < plan.slots ∧ ∃ j, j < q.shares+1 ∧ ∃ group ∈ supportedGroups,
      ∃ s, Channel.Offered s ∧ Active d plan en q a i (offset groups j) group s x := by
  have original := remaining
  obtain ⟨⟨u,xs,right,view,last,t,b,w,hu,req,given,same,done,cap,div,pre,demand,
    op,peer,c,signed,key,lt,alt⟩,_⟩ := remaining
  rcases alt with ⟨fresh,ys,pref,_,notBoth,notLocal,_⟩ | ⟨changed,paired⟩
  · exact (notLocal ((ok u hu req.1 view last t b w done cap fresh xs ys pref).resolve_left
      notBoth)).elim
  obtain ⟨sh,body,j,hj,entry,client,parsed,supported,find,space,computed⟩ := paired
  have hv := ((Origins.SessionProduct.support d.law q k x).mp hx).1
  rw [fixed _ hv] at space computed
  refine ⟨op.sid,lt,j,Nat.lt_succ_of_le hj,entry.group,supported,peer.beforeFinished.suite,
    Origins.issued_suite env.server a u view signed.issued,space,_,_,_,joined,original,computed,?_⟩
  exact ⟨u,xs,right,view,last,t,b,w,op,peer,c,hu,req,given,same,done,cap,div,pre,demand,
    signed,key,rfl,changed,rfl,rfl,sh,body,client,entry,parsed,rfl,find,rfl,rfl⟩

end TlsAuthentication.Foundations.Generator.Machine
