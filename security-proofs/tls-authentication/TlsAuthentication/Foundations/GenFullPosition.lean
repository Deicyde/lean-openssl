module

public import TlsAuthentication.Foundations.GenFullGrid
public import TlsAuthentication.Foundations.GenFullCoincide
public import TlsAuthentication.Foundations.GenExecReplay
import all TlsAuthentication.Foundations.OfferTransfer
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Targets.Environment
import all TlsAuthentication.Targets.Client
import all Spec
import all tls.Random
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# Positioning an offer that draws no host bytes

Setup uses the original row zero. The first flight can keep its
designated row, since its draws are pure. Assign the target's second
row to the retry and recover the entire comparison tape.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn Recorder.Progress

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {a : d.Attacker} {g : Rng}

attribute [local irreducible] Rng.setup Rng.draw

private theorem same_profile (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (seed : en.seed u = en.seed v) :
    d.publicInput u = d.publicInput v := by
  have eq := congrArg (fun x => (en.generate x).1) seed
  rwa [env.registry.sampled u hu,env.registry.sampled v hv] at eq

public theorem start_copy (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (seed : en.seed u = en.seed v)
    (row : setupRow d u = setupRow d v)
    (off : Offered d q a u xs) (start : Started d u g) : Started d v g := by
  obtain ⟨_,_,_,_,_,_,_,cap,_⟩ := off
  obtain ⟨_,_,⟨s,original,_⟩,_⟩ := cap
  change (Spec.TlsConn.setup d.address (d.publicInput u).cfg).run.run (d.host u 0) =
    .done s at original
  have profile := same_profile env hu hv seed
  have left : d.host u 0 .clock 0 / 10^9 = (d.publicInput u).epoch := env.clock u hu 0 0
  have right : d.host v 0 .clock 0 / 10^9 = (d.publicInput v).epoch := env.clock v hv 0 0
  have time : d.host u 0 .clock 0 / 10^9 = d.host v 0 .clock 0 / 10^9 := by
    rw [left,right,profile]
  have actual := setup_rng original
  unfold Started at start
  rw [left,start] at actual
  obtain rfl := Spec.Partial.done.inj actual
  obtain ⟨copy,_⟩ := ReplayHost.start_congr (b := d.host v)
    (plan := (d.game.sample a u).schedule.plan []) (cfg := (d.publicInput u).cfg)
    (env.capacity a u hu) original (fun j hj => congrFun row ⟨j,hj⟩) time
  have setup := setup_rng copy
  rw [right,profile] at setup
  exact setup

public theorem position_quiet (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (seed : en.seed u = en.seed v) (init : d.initial u = d.initial v)
    (off : Offered d q a u xs) (start : Started d u g)
    (quiet : firstUse ⟨d.address,(d.publicInput u).epoch⟩ g (offerRow 1 xs) = 0) :
    ∃ z, d.law.support z ∧ Positioned d en a u z ∧ Started d z g ∧
      data d plan en q v g = data d plan en q z g := by
  obtain ⟨z,hz,aligned,row⟩ := positioned_second env a hu (fun j => d.host v 2 .randomByte j.val)
  have setup := start_copy env hu hz aligned.1 (funext fun j => aligned.2.2.1 j.val j.isLt) off start
  refine ⟨z,hz,aligned,setup,?_⟩
  obtain ⟨meter,_,_,_,_,_,done,cap,pref,demand⟩ := off
  obtain ⟨_,_,actual,run⟩ := transported_offer env (k := 1) (by decide)
    (Nat.le_trans (by decide) env.cost.depth) hu hz aligned.1 aligned.2.2.1 aligned.2.2.2
    pref demand done cap
  obtain rfl := Spec.Partial.done.inj (setup.symm.trans actual)
  have profile := same_profile env hu hz aligned.1
  rw [profile] at quiet demand
  exact coincide env hv hz (seed.symm.trans aligned.1) (init.symm.trans aligned.2.1)
    (fun j hj => (row ⟨j,hj⟩).symm) demand quiet run (Generator.metered env hu meter done cap pref)

end TlsAuthentication.Foundations.Generator.Machine
