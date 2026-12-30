module

public import TlsAuthentication.Foundations.GenExecPair
public import TlsAuthentication.Foundations.GenExecPad
public import TlsAuthentication.Foundations.GenExecRoute
import all TlsAuthentication.Foundations.DrawSwap
import all TlsAuthentication.Foundations.OfferTransfer
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-! # Moving the initial offer while retaining both host samples

The target grid agrees on setup and at the initial draw position.
There is no assertion that a subsequent call sees the same entropy.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
variable {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
  {ys : List Reply} {cfg : Config} {c : Oracle.Instruction} {ε : Rat} {P : Ω → Prop}

@[expose] public def Positioned (d : Deployment Ω S) (en : Enrollment Ω)
    (a : d.Attacker) (u v : Ω) : Prop :=
  en.seed u = en.seed v ∧ d.initial u = d.initial v ∧
  (∀ j, j < d.limits.bytesPerPart →
    d.host u 0 .randomByte j = d.host v 0 .randomByte j) ∧
  (∀ i, 0 < i → i ≤ d.limits.rounds → i = indexFor d en a (en.seed u) (d.initial u) →
    ∀ j, j < d.limits.bytesPerPart → d.host u i .randomByte j = d.host v 1 .randomByte j)

public theorem position_le (env : Conditional.Environment d plan en q)
    (a : d.Attacker) {Q : Ω → Prop}
    (step : ∀ u v, d.law.support u → d.law.support v → Positioned d en a u v → P u → Q v) :
    d.law.probability P ≤ d.law.probability Q := by
  let k := 1
  have positive : 0 < k := Nat.le_refl _
  have limit : k ≤ d.limits.rounds := Nat.le_trans (by decide) env.cost.depth
  let dst : Fin (d.limits.rounds+1) := ⟨k,Nat.lt_succ_of_le limit⟩
  let src := fun seed initial => selected d en a seed initial dst
  let swap := fun seed initial (g : HostGrid d) i => g (flipRows dst (src seed initial) i)
  apply env.coins.host_relabel swap
  · intro seed initial g
    funext i
    exact congrArg g (twice _ _ i)
  intro u v hu hv seed initial eq hit
  refine step u v hu hv ⟨seed,initial,?_,?_⟩ hit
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

public theorem extended_moves (demand : xs.map Prod.fst = requests cfg)
    (extra : ys.map Prod.fst = retrySchedule cfg) :
    (offerRow 1 xs ++ offerRow 2 ys).map Receipt.move = (extended cfg).map Receipt.move := by
  rw [extended,List.map_append,List.map_append,schedule_moves demand,← extra,offerRow,
    List.map_map,List.map_map,List.map_map]
  rfl

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

public theorem initial_obs (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (aligned : Positioned d en a u v)
    (off : Offered d q a u xs)
    (accept : ∀ tail, Oracle.guess (Oracle.eval c (Generator.sent d plan en u xs ++ tail))) :
    Test d plan en v (route ((extended (d.publicInput v).cfg).map Receipt.move) c)
      false (List.replicate q.draws 0) := by
  obtain ⟨meter,view,last,t,b,w,done,cap,pref,demand⟩ := off
  obtain ⟨g,_,setup,run⟩ := transported_offer env (k := 1) (by decide)
    (Nat.le_trans (by decide) env.cost.depth) hu hv aligned.1 aligned.2.2.1 aligned.2.2.2
    pref demand done cap
  refine served_prefix setup run ?_ ?_ ?_
  · rw [List.length_replicate]
    exact Generator.metered env hu meter done cap pref
  · rw [← extended_fixed env.enrollment hu hv,schedule_moves demand,extended,List.map_append]
    exact ⟨_,rfl⟩
  · rw [← aux_eq env.registry hu hv aligned.1 aligned.2.1]
    exact accept

end TlsAuthentication.Foundations.Generator.Machine
