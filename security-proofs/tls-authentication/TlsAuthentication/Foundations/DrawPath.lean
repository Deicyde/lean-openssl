module

public import TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Targets.Game
public import TlsAuthentication.Foundations.AlignRandom
import all TlsAuthentication.Foundations.ReplayLog
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Targets.Environment
import all TlsAuthentication.Targets.Client
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# All generator calls along a completed API execution

Part numbers are taken from the executed branch. Every statement is on
the original sample and host. The meter accounts for failed setup draws
and every successful request in the actual handshake.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment Foundations
open Foundations.Generator (Served Receipt receipts volume events)

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω}

private theorem parts {i : Nat} {s last : State} {xs : List (Call × Result)}
    {p : Plan Call Result World} {w : World} {t : Trace}
    (clock : ∀ j, d.host ω j .clock 0 / 10^9 = (d.publicInput ω).epoch)
    (path : Branch p xs w) (limit : stepBudget (spec d.address) (d.host ω) d.limits p i s)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (prev : Possible Total (core s)) (live : last.stage ≠ .failed)
    (logged : Logged (instrument actual) d.address (d.host ω) i s xs last t) :
    ∃ rs, rs.map Receipt.event = events t ∧ rs.length + volume rs = Meter.charges t ∧
      ∀ j, j ≤ i → ∀ used, Served d ω s.rng j used rs last.rng := by
  induction logged generalizing p with
  | nil => exact ⟨[],rfl,rfl,fun _ _ _ => .nil⟩
  | @cons i s q r mid chunk later last rest original traced _ _ random active more ih =>
    cases path with
    | @ask _ next _ _ _ path =>
      obtain ⟨c,rfl⟩ := cmds q List.mem_cons_self
      have nextCmd := fun q (m : q ∈ later.map Prod.fst) => cmds q (List.mem_cons_of_mem _ m)
      have midLive := plays_alive (logged_plays more) nextCmd live
      let n := ((spec d.address).step s c.call).run.runFrom (d.host ω (i+1)) (fun _ => 0)
      have eq : ((spec d.address).step s c.call).run.runFrom (d.host ω (i+1)) (fun _ => 0) =
          (.done (mid,r),n.2) := Prod.ext original rfl
      erw [stepBudget.eq_def (spec d.address) (d.host ω) d.limits (.ask c.call next) i s] at limit
      dsimp only at limit
      erw [eq] at limit
      obtain ⟨calls,fits,remaining⟩ := limit
      have reachable : Possible Total (core mid) := by
        obtain ⟨cfg,past,raw,out,prior⟩ := prev
        obtain ⟨_,_,_,_,_,_,_,_,_,_,post⟩ := advance (actual_advances d.address cfg) c
          (s := s) (host := d.host ω) (i := i) prior original midLive
        exact ⟨cfg,_,_,_,post⟩
      obtain ⟨tail,action,charge,post⟩ := ih path remaining nextCmd reachable live
      refine ⟨receipts (i+1) chunk ++ tail,?_,?_,?_⟩
      · rw [List.map_append,Generator.receipts_events,action,Generator.events_append]
      · have front := Generator.charge_eq (i+1) chunk
        simp only [List.length_append,volume,Meter.charges,List.map_append,List.sum_append] at front charge ⊢
        omega
      intro j hj used
      have before : j < i+1 := Nat.lt_succ_of_le hj
      by_cases connect : c.call = .connect
      · have alive := previous_alive (addr := d.address) (host := d.host ω) (i := i)
          (s := s) c original midLive
        have marked := stamped (log := actual) (addr := d.address) (s := s) (q := c.call)
          (ans := d.host ω (i+1)) original
        rw [traced,ite_eq_left connect] at marked
        have chunkEq := (Prod.mk.inj (Spec.Partial.done.inj marked)).2
        rw [connect] at original
        change ((spec d.address).step s c.call |>.run.runFrom (d.host ω (i+1))
          (fun _ => 0)).2 .randomByte ≤ d.limits.bytesPerPart at fits
        rw [connect] at fits
        have counted := causal_replay_count prev alive midLive original
        rw [clock] at counted
        rw [chunkEq]
        exact Generator.replay_part (Nat.succ_pos _) (Nat.le_of_lt before) calls
          (by rw [ite_eq_right (Nat.ne_of_gt before)];rfl) counted fits post
      · have empty := active connect
        rw [empty] at random ⊢
        have same : s.rng = mid.rng := Option.some.inj (show some s.rng = some mid.rng from random)
        rw [same]
        exact post j (Nat.le_of_lt before) used

public theorem captured_draws {plan : ServicePlan S} {en : Enrollment Ω} {q : Resources}
    (env : Conditional.Environment d plan en q)
    {a : d.Attacker} {v : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (within : ¬ Meter.Overrun d q.draws a ω)
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) v last t b w) :
    let p := d.publicInput ω
    let ctx := Env.mk d.address p.epoch
    ∃ rng fee rs, (Rng.setup ctx p.cfg).run.run (d.host ω 0) = .done rng ∧
      (Meter.setupDraws ctx p.cfg).run.run (d.host ω 0) = .done (rng,fee) ∧
      116 ≤ fee ∧ rs.map Receipt.event = events t ∧ rs.length + volume rs = Meter.charges t ∧
      fee + (rs.length + volume rs) ≤ q.draws ∧ Served d ω rng 0 0 rs last.rng := by
  dsimp only
  have clock (j : Nat) : d.host ω j .clock 0 / 10^9 = (d.publicInput ω).epoch :=
    env.clock ω hw j 0
  obtain ⟨_,connected,⟨s,init,logged⟩,_,_,run,_⟩ := cap
  have setup := Generator.setup_rng init
  change (Rng.setup ⟨d.address,d.host ω 0 .clock 0 / 10^9⟩ (d.publicInput ω).cfg).run.run
    (d.host ω 0) = .done s.rng at setup
  rw [clock] at setup
  obtain ⟨fee,lower,meter⟩ := Meter.setup_erasure _ _ _ setup
  have charged : fee + Meter.charges t ≤ q.draws := by
    apply Nat.le_of_not_lt
    intro over
    apply within
    unfold Meter.Overrun
    dsimp only
    rw [meter]
    obtain ⟨cont,prefixPath,_⟩ := Runs.split (pre := t) (tail := []) (by simpa only
      [List.append_nil] using run)
    exact Or.inr ⟨v,s,v.log,instrument actual,last,t,cont,done,init,rfl,List.prefix_refl _,
      (actual_recording d env.clock env.framing).erases,logged,prefixPath,over⟩
  have limit := env.capacity a ω hw
  obtain ⟨_,remaining⟩ := ReplayHost.start_congr (b := d.host ω)
    (plan := (d.game.sample a ω).schedule.plan []) limit init (fun _ _ => rfl) rfl
  have cmds := Bridge.schedule_calls (p := (d.game.sample a ω).schedule)
    (past := []) (execute_iff.mp done).1
  have live : last.stage ≠ .failed := by rw [connected]; intro bad; cases bad
  have prev : Possible Total (core s) := by
    obtain ⟨rng,rfl⟩ := started (x := d.game.sample a ω) init
    exact ⟨_,[],[],[],init_total _ rng⟩
  obtain ⟨rs,action,price,replay⟩ := parts clock (execute_iff.mp done).1 remaining cmds prev live logged
  exact ⟨s.rng,fee,rs,setup,meter,lower,action,price,by rwa [price],replay 0 (Nat.le_refl 0) 0⟩

end TlsAuthentication.Targets.Recorder
