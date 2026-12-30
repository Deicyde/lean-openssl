module

public import TlsAuthentication.Foundations.GenExecRows
public import TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Foundations.ShareCasesLaw
import all tls.Random
import all HostComp
import all Partial

/-! # An offer comparison with one charged decision

The comparison pays once for the whole request schedule. The ideal
event uses the actual counter determined before sampling the ideal tape.
Neither circuit receives a label, a supported index or the counter.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Signatures.Order.BitsTest

variable {Ξ : Type} {law : Law Ξ} {project : Ξ → Ω} {coins : Ξ → Bytes}
  {P : Ω → Prop} {ε : Rat} {depth base : Nat}

attribute [local irreducible] Rng.setup released Oracle.eval

@[expose] public def Hard (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (depth base : Nat) : Prop :=
  Difficult depth base (fun r : Row d plan en q a P => r.val.1)
    [⟨fun _ => True,fun r => r.val.2⟩]

public theorem compare (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (joint : Product d.law law project coins q.generator.bytesPerPart)
    (sub : ∀ u, d.law.support u → P u → ∃ xs, Offered d q a u xs)
    (paid : Affordable q depth base) (possible : ¬ Hard d plan en q a P depth base) :
    d.law.probability P ≤
      law.probability (fun x => Linked d plan en q a P (project x) (coins x)) + ε := by
  have test := Classical.byContradiction (fun h => possible (difficult_iff.mpr h))
  obtain ⟨op,room,ok⟩ := compile_test env.cost (row_size env) paid test
  have lower : d.law.probability P ≤ d.law.probability (OfferReal d plan en q a op) := by
    apply Origins.event_le
    intro u hu hit
    obtain ⟨xs,present⟩ := sub u hu hit
    let key := Generator.sent d plan en u xs
    have pos : OfferedBits d plan en q a P key := ⟨_,_,hu,hit,present,rfl⟩
    let r : Row d plan en q a P := ⟨(key,true),.inl ⟨pos,rfl⟩⟩
    obtain ⟨meter,view,last,t,b,w,done,cap,pref,demand⟩ := present
    exact ⟨meter,view,last,t,b,w,done,cap,xs,pref,demand,(ok r).mpr rfl⟩
  refine Rat.le_trans lower (Rat.le_trans (offer_game env gen joint a room)
    (Rat.add_le_add_right.mpr (Origins.event_le _ ?_)))
  rintro x hx ⟨g,setup,yes⟩
  apply Classical.byContradiction
  intro no
  let n := released d (project x) {rng := g, ideal := List.replicate q.draws 0}
    (schedule (d.publicInput (project x)).cfg)
  let key := supplied d plan en (project x) n (coins x)
  have present : Provided d plan en q (project x) (coins x) key := ⟨g,setup,rfl⟩
  let r : Row d plan en q a P := ⟨(key,false),.inr ⟨_,_,
    Origins.ShareCases.marginal_support joint x hx,joint.1.1 x hx,present,no,rfl⟩⟩
  have wrong : false = true := (ok r).mp yes
  contradiction

public theorem offered_hit {T : Dictionary.Predicate}
    (hit : Dictionary.Hit d q a T u) : ∃ xs, Offered d q a u xs := by
  obtain ⟨meter,view,done,_,_,last,t,b,w,cap,_⟩ := hit
  obtain ⟨xs,pref,demand⟩ := offer_prefix cap
  exact ⟨xs,meter,view,last,t,b,w,done,cap,pref,demand⟩

end TlsAuthentication.Foundations.Generator.Machine
