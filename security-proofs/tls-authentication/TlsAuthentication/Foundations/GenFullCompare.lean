module

public import TlsAuthentication.Foundations.GenFullClassify
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-!
# Comparing complete live observations with ideal generator inputs

The probability transport must cover supported starts producing the
complete observed input. The oracle test is paid for once on the full
schedule. The ideal side charges only inputs indistinguishable from
one of these complete observations.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn
open Origins.SessionProduct (law Draw project)
open ServiceMass (Required)
open Signatures.Order.BitsTest (difficult_iff)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {k depth base : Nat} {ε : Rat}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

private theorem full_bound (env : Conditional.Environment d plan en q)
    (r : FullRow d plan en q a k) : r.val.1.length ≤ q.endpoint*q.endpoint := by
  rcases r.property with ⟨⟨_,v,g,_,_,_,hv,_,_,eq,_⟩,_⟩ | ⟨x,g,hx,_,eq,_⟩
  · rw [eq]
    exact data_length env hv g
  rw [eq]
  exact ideal_length env ((Origins.SessionProduct.support _ _ _ x).mp hx).1 _ _

public theorem compare_full (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (paid : Affordable q depth base)
    (easy : ¬ FullHard d plan en q a k depth base)
    (move : ∀ P : Ω → Prop, (∀ v g, d.law.support v → Started d v g →
      FullLive d plan en q a (data d plan en q v g) → P v) →
        d.law.probability (Required d q a) ≤ d.law.probability P) :
    d.law.probability (Required d q a) ≤
      (law d.law q k).probability (FullJoined d plan en q a) + ε := by
  have test := Classical.byContradiction (fun h => easy (difficult_iff.mpr h))
  obtain ⟨op,room,ok⟩ := compile_test env.cost (full_bound env) paid test
  have joint := Origins.SessionProduct.product d.law q k (Nat.le_trans (by decide) env.cost.draws)
  obtain ⟨w,hw⟩ := d.law.exists_support
  have gap := (real_gap gen joint (extended_eligible env hw room)
    (ref := List.replicate q.draws 0) List.length_replicate).1
  refine Rat.le_trans (move _ ?_) (Rat.le_trans gap
    (Rat.add_le_add_right.mpr (Origins.event_le _ ?_)))
  · intro v g hv setup live
    let r : FullRow d plan en q a k := ⟨(data d plan en q v g,true),.inl ⟨live,rfl⟩⟩
    rw [extended_fixed env.enrollment hw hv]
    unfold Started at setup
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
    let r : FullRow d plan en q a k :=
      ⟨(replacement d plan en q (project x) g (tape x),false),
        .inr ⟨x,g,hx,setup,rfl,no,rfl⟩⟩
    have wrong : false = true := (ok r).mp ((masked_test len setup _ op).mp yes)
    contradiction

end TlsAuthentication.Foundations.Generator.Machine
