module

public import TlsAuthentication.Foundations.SignGeneralClient
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Assembly
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# A common signing schedule for each enrollment and fixed advice

Disjoint successful runs need not share private state or host answers
beyond the budget. Comparing the actual server and client histories
requires only the public profile, credentials, initial slots and the
prescribed ephemeral and host fields.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Targets.Recorder Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker}
  {u v : Ω} {x y : Observation} {z : Advice d} {seed : Bytes}

private theorem split_fields {f g : Nat → Bytes} {ids : List Nat}
    (lengths : ∀ i ∈ ids, (f i).length = (g i).length)
    (eq : ids.flatMap f = ids.flatMap g) : ∀ i ∈ ids, f i = g i := by
  induction ids with
  | nil => simp
  | cons j rest ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at eq
    obtain ⟨first,tail⟩ := List.append_inj eq (lengths _ List.mem_cons_self)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact first
    exact ih (fun k hk => lengths k (List.mem_cons_of_mem _ hk)) tail i mem

public theorem initial_sync (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v) (seed : en.seed u = en.seed v)
    (fixed : advice d plan u = advice d plan v) :
    Sync d.server plan (d.initial u) (d.initial v) := by
  obtain ⟨pub,_,keys⟩ := env.registry.agree hu hv seed
  obtain ⟨left,slots⟩ := env.server.initial u hu
  obtain ⟨right,slots'⟩ := env.server.initial v hv
  refine ⟨left.trans (pub.trans right.symm),keys,?_,fun i _ => (slots i).trans (slots' i).symm⟩
  intro i hi
  have eph : ephemeralTape d plan u = ephemeralTape d plan v := (Prod.mk.inj fixed).1
  refine split_fields ?_ eph i (List.mem_range.mpr hi)
  intro k hk
  exact (env.coins.lengths _ hu k (List.mem_range.mp hk)).1.trans
    (env.coins.lengths _ hv k (List.mem_range.mp hk)).1.symm

@[expose] public noncomputable def requested (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (u : Ω) (x : Observation) : ReadLog :=
  reads d.server plan (d.game.script a u) (d.initial u) x.log

public theorem common_prefix (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (seed : en.seed u = en.seed v) (fixed : advice d plan u = advice d plan v)
    (run : execute (spec d.address) (d.game.sample a u).input = .done x)
    (run' : execute (spec d.address) (d.game.sample a v).input = .done y)
    (yes : (Call.connect,Result.ret 1) ∈ x.log)
    (yes' : (Call.connect,Result.ret 1) ∈ y.log) :
    Compatible (requested d plan a u x) (requested d plan a v y) := by
  have pub := (env.registry.agree hu hv seed).1
  have clock (j : Nat) : d.host u j .clock 0 / 10^9 = d.host v j .clock 0 / 10^9 :=
    (env.clock u hu j 0).trans ((congrArg (fun p => p.epoch) pub).trans (env.clock v hv j 0).symm)
  have grid (i : Nat) (hi : i < d.limits.rounds+1) (j : Nat) (hj : j < d.limits.bytesPerPart) :
      d.host u i .randomByte j = d.host v i .randomByte j :=
    congrFun (congrFun (Prod.mk.inj fixed).2 ⟨i,hi⟩) ⟨j,hj⟩
  have recOK := (actual_recording d env.clock env.framing).all
  have path := (execute_iff.mp run).1
  have path' := (execute_iff.mp run').1
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a u).schedule)
    (past := []) path).mpr yes
  obtain ⟨sent',world'⟩ := (acceptance_iff (p := (d.game.sample a v).schedule)
    (past := []) path').mpr yes'
  obtain ⟨last,t,_,_,_,connected,⟨st,init,log⟩,_⟩ := recOK a u x sent hu run world
  obtain ⟨other,z,_,_,_,_,⟨st',init',log'⟩,_⟩ := recOK a v y sent' hv run' world'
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
  unfold requested
  rw [← script]
  exact compatible_reads (addr := d.address) (a := d.host u) (b := d.host v)
    (pending := []) (prior := []) env.server _ clock grid (initial_sync env hu hv seed fixed)
    path path' limit prior live log log'

end TlsAuthentication.Foundations.Signatures.Order
