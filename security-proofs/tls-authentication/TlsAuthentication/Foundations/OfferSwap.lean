module

public import TlsAuthentication.Foundations.DrawRelabel
public import TlsAuthentication.Foundations.DrawLaw
import all TlsAuthentication.Targets.Client

public import TlsAuthentication.Foundations.DrawSwap
public import TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Foundations.DrawSwap

/-! # Move arbitrary predicates on the actual initial offer to one fixed row

The predicate can retain the entire public input and all private replies.
The transposition uses only independent pre-deployment data.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker}

open Recorder.Progress

@[expose] public def CapturedOffer (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (P : Bits → List Reply → Prop) (ω : Ω) : Prop :=
  ∃ view last t b w,
    Composition.execute (spec d.address) (d.game.sample a ω).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a ω) view last t b w ∧
    ∃ xs : List Reply, xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput ω).cfg ∧
      P (Probe.aux d plan en ω) xs

public theorem offer_transport (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (P : Bits → List Reply → Prop) {k : Nat} (positive : 0 < k)
    (limit : k ≤ d.limits.rounds) :
    d.law.probability (CapturedOffer d plan en a P) ≤
      d.law.probability (fun ω => ∃ xs, P (Probe.aux d plan en ω) xs ∧
        xs.map Prod.fst = requests (d.publicInput ω).cfg ∧ Offered d ω xs k) := by
  let dst : Fin (d.limits.rounds+1) := ⟨k,Nat.lt_succ_of_le limit⟩
  let src := fun seed initial => selected d en a seed initial dst
  let swap := fun seed initial (g : HostGrid d) i => g (flipRows dst (src seed initial) i)
  apply env.coins.host_relabel swap
  · intro seed initial g
    funext i
    exact congrArg g (twice _ _ i)
  rintro u v hu hv seed initial eq ⟨view,last,t,b,w,done,cap,xs,pref,demand,hit⟩
  have profile : d.publicInput u = d.publicInput v := by
    have eq := congrArg (fun x => (en.generate x).1) seed
    rwa [env.registry.sampled u hu,env.registry.sampled v hv] at eq
  refine ⟨xs,?_,by rw [← profile]; exact demand,
    transported_offer env positive limit hu hv seed ?_ ?_ pref demand done cap⟩
  · rw [← aux_eq env.registry hu hv seed initial]
    exact hit
  · intro j hj
    let z : Fin (d.limits.rounds+1) := ⟨0,Nat.succ_pos _⟩
    have left : z ≠ dst := fun h => (Nat.ne_of_lt positive) (congrArg Fin.val h)
    have right : z ≠ src (en.seed u) (d.initial u) := fun h =>
      Nat.ne_of_lt (selected_positive (en := en) (a := a) (k := dst) positive _ _)
        (congrArg Fin.val h)
    have cell := congrFun (congrFun eq z) ⟨j,hj⟩
    simp only [swap,flipRows,ite_eq_right left,ite_eq_right right] at cell
    exact cell
  · intro i pos bound chosen j hj
    have cell := congrFun (congrFun eq dst) ⟨j,hj⟩
    subst i
    simp only [swap,flipRows,ite_true,src,selected,dite_eq_left (And.intro pos bound)] at cell
    exact cell

end TlsAuthentication.Foundations.Generator
