module

public import TlsAuthentication.Foundations.SignGeneralConsistent
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Assembly
import all TlsAuthentication.Foundations.SignGeneralAdvice
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Equal oracle replies determine the captured flight

The comparison uses the actual validating recorder, with no
restriction on which enrollment or signing randomness was sampled.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Targets.Recorder Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker}
  {u v : Ω} {x y : Observation} {z : Advice d} {seed : Bytes}

public theorem visible (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (pub : d.publicInput u = d.publicInput v)
    (fixed : advice d plan u = advice d plan v) :
    Visible d.server plan (d.initial u) (d.initial v) := by
  obtain ⟨left,slots⟩ := env.server.initial u hu
  obtain ⟨right,slots'⟩ := env.server.initial v hv
  refine ⟨left.trans (pub.trans right.symm),?_,fun i _ => (slots i).trans (slots' i).symm⟩
  intro i hi
  have eph : ephemeralTape d plan u = ephemeralTape d plan v := (Prod.mk.inj fixed).1
  refine split_fields ?_ eph i (List.mem_range.mpr hi)
  intro k hk
  exact (env.coins.lengths _ hu k (List.mem_range.mp hk)).1.trans
    (env.coins.lengths _ hv k (List.mem_range.mp hk)).1.symm

public theorem Consistent.padded {P : Prop} {rs ts : List Row}
    (h : Consistent P rs ts) (n : Nat) :
    Consistent P (rs ++ List.replicate (n-rs.length) skip)
      (ts ++ List.replicate (n-ts.length) skip) := by
  induction h generalizing n with
  | nil done =>
    simp only [List.nil_append,List.length_nil,Nat.sub_zero]
    induction n with
    | zero => exact .nil done
    | succ _ ih =>
      rw [List.replicate_succ]
      exact .cons rfl (fun _ => ih)
  | cons same _ ih =>
    simp only [List.cons_append,List.length_cons,Nat.sub_add_eq]
    refine .cons same (fun eq => ?_)
    simpa only [Nat.sub_sub, Nat.add_comm] using ih eq (n-1)

public theorem consistent (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (pub : d.publicInput u = d.publicInput v) (fixed : advice d plan u = advice d plan v)
    (run : execute (spec d.address) (d.game.sample a u).input = .done x)
    (run' : execute (spec d.address) (d.game.sample a v).input = .done y)
    {last other : Spec.TlsConn.State} {t t' : Trace} {b b' : Wire} {w w' : Flight}
    (cap : Captured (instrument actual) d.address (d.game.sample a u) x last t b w)
    (cap' : Captured (instrument actual) d.address (d.game.sample a v) y other t' b' w') :
    Consistent (w = w') (calls d plan a u x) (calls d plan a v y) := by
  have clock (j : Nat) : d.host u j .clock 0 / 10^9 = d.host v j .clock 0 / 10^9 :=
    (env.clock u hu j 0).trans ((congrArg (fun p => p.epoch) pub).trans (env.clock v hv j 0).symm)
  have grid (i : Nat) (hi : i < d.limits.rounds+1) (j : Nat) (hj : j < d.limits.bytesPerPart) :
      d.host u i .randomByte j = d.host v i .randomByte j :=
    congrFun (congrFun (Prod.mk.inj fixed).2 ⟨i,hi⟩) ⟨j,hj⟩
  have path := (execute_iff.mp run).1
  have path' := (execute_iff.mp run').1
  obtain ⟨_,connected,⟨st,init,log⟩,out,_⟩ := cap
  obtain ⟨_,_,⟨st',init',log'⟩,out',_⟩ := cap'
  obtain ⟨setup',limit⟩ := ReplayHost.start_congr (b := d.host v) (l := d.limits)
    (plan := (d.game.sample a u).schedule.plan []) (env.capacity a u hu) init
    (grid 0 (Nat.succ_pos _)) (clock 0)
  change (setup d.address (d.publicInput v).cfg).run.run (d.host v 0) = .done st' at init'
  rw [← pub] at init'
  have same : st = st' := Spec.Partial.done.inj (setup'.symm.trans init')
  subst st'
  have prior : Possible Total (core st) := by
    obtain ⟨rng,rfl⟩ := started (x := d.game.sample a u) init
    exact ⟨_,[],[],[],init_total _ rng⟩
  have live : last.stage ≠ .failed := by rw [connected]; intro eq; cases eq
  have script : d.game.script a u = d.game.script a v :=
    congrArg (d.game.interpret d.limits.work a) pub
  change Branch ((compile d.server (d.game.script a v) (d.initial v) []).plan [])
    y.log y.world at path'
  rw [← script] at path'
  unfold calls actualRows
  rw [← script]
  have h := rows_consistent (addr := d.address) (a := d.host u) (b := d.host v)
    (pending := []) (pending' := []) (prior := []) (prior' := []) env.server _ clock grid
    (visible env hu hv pub fixed) path path' limit prior live log log'
  apply Consistent.padded
  exact h.map (fun eq => by
    rw [eq] at out
    exact (Prod.mk.inj (Option.some.inj (out.symm.trans out'))).2)

end TlsAuthentication.Foundations.Signatures.Order
