module

public import TlsAuthentication.Foundations.GenExecWidth
public import TlsAuthentication.Foundations.GenExecSelected
public import TlsAuthentication.Foundations.GenExecChannel
import all TlsAuthentication.Foundations.OfferTransfer
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-! # Real input to the extended comparison -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
variable {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
  {ys : List Reply} {cfg : Config} {c : Oracle.Instruction} {ε : Rat} {P : Ω → Prop}
variable {g : Rng}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

@[expose] public def Started (d : Deployment Ω S) (v : Ω) (g : Rng) : Prop :=
  (Rng.setup ⟨d.address,(d.publicInput v).epoch⟩ (d.publicInput v).cfg).run.run
    (d.host v 0) = .done g

public theorem head_data (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (aligned : Positioned d en a u v)
    (off : Offered d q a u xs)
    (start : Started d v g) :
    ∃ tail, data d plan en q v g = Generator.sent d plan en u xs ++ tail := by
  obtain ⟨meter,view,last,t,b,w,done,cap,pref,demand⟩ := off
  obtain ⟨_,_,setup,run⟩ := transported_offer env (k := 1) (by decide)
    (Nat.le_trans (by decide) env.cost.depth) hu hv aligned.1 aligned.2.2.1 aligned.2.2.2
    pref demand done cap
  obtain rfl := Spec.Partial.done.inj (start.symm.trans setup)
  have space : volume (offerRow 1 xs) ≤ (List.replicate q.draws (0 : UInt8)).length := by
    rw [List.length_replicate]
    exact Generator.metered env hu meter done cap pref
  have front : (offerRow 1 xs).map Receipt.move <+:
      (extended (d.publicInput v).cfg).map Receipt.move := by
    rw [← extended_fixed env.enrollment hu hv,schedule_moves demand,extended,List.map_append]
    exact ⟨_,rfl⟩
  obtain ⟨tail,eq,_⟩ := served_observation run space front (Probe.aux d plan en v)
  rw [Generator.sent,aux_eq env.registry hu hv aligned.1 aligned.2.1]
  exact ⟨tail,eq⟩

public theorem all_data (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (aligned : Positioned d en a u v)
    (start : Started d v g) (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (extra : ys.map Prod.fst = retrySchedule (d.publicInput u).cfg)
    (short : volume (offerRow 1 xs ++ offerRow 2 ys) ≤ q.draws)
    (ok : TwoBlocks d en a u xs ys) :
    data d plan en q v g = both d plan en u xs ys := by
  obtain ⟨_,_,setup,run⟩ := ok v hv aligned
  obtain rfl := Spec.Partial.done.inj (start.symm.trans setup)
  have space : volume (offerRow 1 xs ++ offerRow 2 ys) ≤
      (List.replicate q.draws (0 : UInt8)).length := by rwa [List.length_replicate]
  have eq := (extended_moves demand extra).trans
    (congrArg (List.map Receipt.move) (extended_fixed env.enrollment hu hv))
  obtain ⟨tail,read,stop⟩ := served_observation run space ⟨[],(List.append_nil _).trans eq⟩
    (Probe.aux d plan en v)
  rw [stop eq,List.append_nil] at read
  rw [both,aux_eq env.registry hu hv aligned.1 aligned.2.1]
  exact read

end TlsAuthentication.Foundations.Generator.Machine
