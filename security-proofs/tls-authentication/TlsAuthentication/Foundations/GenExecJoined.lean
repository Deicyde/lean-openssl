module

public import TlsAuthentication.Foundations.GenExecReplay
public import TlsAuthentication.Foundations.GenExecFront
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-! # The extended test on precisely the supported observations

The labels are required on actual generator inputs. This lets the
circuit inspect the final responses even if the client never requested
a second share, without imposing any rule on impossible inputs.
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

@[expose] public def Live (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (bits : Bits) : Prop :=
  ∃ u v g, d.law.support u ∧ Required d q a u ∧ d.law.support v ∧ Positioned d en a u v ∧
    Started d v g ∧ bits = data d plan en q v g

@[expose] public def replacement (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (v : Ω) (g : Rng) (bs : Bytes) :=
  let rs := extended (d.publicInput v).cfg
  Probe.aux d plan en v ++ masked rs
    (released d v {rng := g,ideal := List.replicate q.draws 0} rs) bs

@[expose] public def Joined (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) : Prop :=
  ∃ g left, Started d (project x) g ∧ Live d plan en q a left ∧
    ReplayInput.Same left (replacement d plan en q (project x) g (tape x))

public abbrev LongRow (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (k : Nat) :=
  {z : Bits × Bool // (Live d plan en q a z.1 ∧ z.2 = true) ∨
    ∃ x g, (law d.law q k).support x ∧ Started d (project x) g ∧
      z.1 = replacement d plan en q (project x) g (tape x) ∧
      ¬ Joined d plan en q a x ∧ z.2 = false}

@[expose] public def LongHard (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (k depth base : Nat) :=
  Difficult depth base (fun r : LongRow d plan en q a k => r.val.1)
    [⟨fun _ => True,fun r => r.val.2⟩]

private theorem bound (env : Conditional.Environment d plan en q)
    (r : LongRow d plan en q a k) : r.val.1.length ≤ q.endpoint*q.endpoint := by
  rcases r.property with ⟨⟨_,v,g,_,_,hv,_,_,eq⟩,_⟩ | ⟨x,g,hx,_,eq,_⟩
  · rw [eq]
    exact data_length env hv g
  rw [eq]
  exact ideal_length env ((Origins.SessionProduct.support _ _ _ x).mp hx).1 _ _

public theorem compare_both (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (paid : Affordable q depth base)
    (easy : ¬ LongHard d plan en q a k depth base) :
    d.law.probability (Required d q a) ≤
      (law d.law q k).probability (Joined d plan en q a) + ε := by
  have test := Classical.byContradiction (fun h => easy (difficult_iff.mpr h))
  obtain ⟨op,room,ok⟩ := compile_test env.cost (bound env) paid test
  have joint := Origins.SessionProduct.product d.law q k (Nat.le_trans (by decide) env.cost.draws)
  obtain ⟨w,hw⟩ := d.law.exists_support
  have gap := (real_gap gen joint (extended_eligible env hw room)
    (ref := List.replicate q.draws 0) List.length_replicate).1
  refine Rat.le_trans (position_le env a ?_) (Rat.le_trans gap
    (Rat.add_le_add_right.mpr (Origins.event_le _ ?_)))
  · intro u v hu hv aligned hit
    obtain ⟨xs,_,view,last,t,b,w',done,cap,pref,demand⟩ :=
      offered_hit (T := Origins.Divergence) hit
    obtain ⟨g,_,setup,_⟩ := transported_offer env (k := 1) (by decide)
      (Nat.le_trans (by decide) env.cost.depth) hu hv aligned.1 aligned.2.2.1 aligned.2.2.2
      pref demand done cap
    let r : LongRow d plan en q a k := ⟨(data d plan en q v g,true),
      .inl ⟨⟨u,v,g,hu,hit,hv,aligned,setup,rfl⟩,rfl⟩⟩
    rw [extended_fixed env.enrollment hw hv]
    simp only [Test,setup]
    exact (ok r).mpr rfl
  intro x hx yes
  have hv := ((Origins.SessionProduct.support _ _ _ x).mp hx).1
  have len : (tape x).length = q.draws := joint.1.1 x hx
  rw [extended_fixed env.enrollment hw hv] at yes
  cases setup : (Rng.setup ⟨d.address,(d.publicInput (project x)).epoch⟩
      (d.publicInput (project x)).cfg).run.run (d.host (project x) 0) with
  | loops => simp only [Test,setup] at yes
  | done g =>
    apply Classical.byContradiction
    intro no
    let r : LongRow d plan en q a k :=
      ⟨(replacement d plan en q (project x) g (tape x),false),
        .inr ⟨x,g,hx,setup,rfl,no,rfl⟩⟩
    have wrong : false = true := (ok r).mp ((masked_test len setup _ op).mp yes)
    contradiction

end TlsAuthentication.Foundations.Generator.Machine
