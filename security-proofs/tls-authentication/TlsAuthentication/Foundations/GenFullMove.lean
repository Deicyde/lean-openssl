module

public import TlsAuthentication.Foundations.GenFullPrefix
public import TlsAuthentication.Foundations.GenFullPosition
public import TlsAuthentication.Foundations.GenFullClassify
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Random
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Couple both actual offers across the host permutation -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open ServiceMass (Required)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {a : d.Attacker} {g : Rng} {xs ys : List Reply}
  {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

public theorem moved_data (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (seed : en.seed u = en.seed v) (init : d.initial u = d.initial v)
    (off : Offered d q a u xs) (start : Started d u g) (moved : Moved d en a u v g xs) :
    CompleteData d plan en q a u xs (data d plan en q v g) := by
  intro view last t b w done cap pre fresh
  obtain ⟨meter,_,_,_,_,_,_,_,_,demand⟩ := off
  obtain ⟨ys,pref,extra⟩ := fresh_block cap pre demand fresh
  refine ⟨ys,pref,extra,?_⟩
  have profile : d.publicInput u = d.publicInput v := by
    have eq := congrArg (fun x => (en.generate x).1) seed
    rwa [env.registry.sampled u hu,env.registry.sampled v hv] at eq
  obtain ⟨_,run⟩ := copy_pair env hu start done cap demand extra pref (by rw [profile]) moved
  have short := blocks_fit env hu meter done cap pref
  have space : volume (offerRow 1 xs ++ offerRow 2 ys) ≤
      (List.replicate q.draws (0 : UInt8)).length := by rwa [List.length_replicate]
  have eq := (extended_moves demand extra).trans
    (congrArg (List.map Receipt.move) (extended_fixed env.enrollment hu hv))
  obtain ⟨tail,read,stop⟩ := served_observation run space ⟨[],(List.append_nil _).trans eq⟩
    (Probe.aux d plan en v)
  rw [stop eq,List.append_nil] at read
  rw [both,aux_eq env.registry hu hv seed init]
  exact read

public theorem moved_live (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (seed : en.seed u = en.seed v) (init : d.initial u = d.initial v)
    (row : setupRow d u = setupRow d v)
    (hit : Required d q a u) (off : Offered d q a u xs) (start : Started d u g)
    (moved : Moved d en a u v g xs) :
    FullLive d plan en q a (data d plan en q v g) := by
  have actual := moved_data env hu hv seed init off start moved
  by_cases quiet : firstUse ⟨d.address,(d.publicInput u).epoch⟩ g (offerRow 1 xs) = 0
  · obtain ⟨z,hz,aligned,setup,equal⟩ := position_quiet env hu hv seed init off start quiet
    exact ⟨u,z,g,xs,hu,hit,hz,aligned,setup,equal,off,actual⟩
  refine ⟨u,v,g,xs,hu,hit,hv,⟨seed,init,fun j hj => congrFun row ⟨j,hj⟩,?_⟩,
    start_copy env hu hv seed row off start,rfl,off,actual⟩
  intro i pos bound chosen
  unfold Moved at moved
  dsimp only at moved
  rw [ite_eq_right quiet,firstIndex_offer env hu off start (Nat.pos_of_ne_zero quiet),
    ← chosen] at moved
  exact moved pos bound

public theorem move_full (env : Conditional.Environment d plan en q) (a : d.Attacker) (P : Ω → Prop)
    (step : ∀ v g, d.law.support v → Started d v g →
      FullLive d plan en q a (data d plan en q v g) → P v) :
    d.law.probability (Required d q a) ≤ d.law.probability P := by
  refine relabel_first env (firstIndex d en a) (destination d en) ?_
  intro u v hu hv seed init row perm hit
  obtain ⟨xs,off⟩ := offered_hit (T := Origins.Divergence) hit
  have offered := off
  obtain ⟨_,_,_,_,_,_,done,cap,_,_⟩ := off
  obtain ⟨g,_,start,_⟩ := indexed_capture env hu done cap
  refine step v g hv (start_copy env hu hv seed row offered start)
    (moved_live env hu hv seed init row hit offered start ?_)
  dsimp only at perm
  rw [destination_eq env hu offered start] at perm
  unfold Moved
  dsimp only
  intro pos bound
  have depth : 2 ≤ d.limits.rounds := Nat.le_trans (by decide) env.cost.depth
  exact perm pos bound (by split <;> decide) (by split <;> omega)

end TlsAuthentication.Foundations.Generator.Machine
