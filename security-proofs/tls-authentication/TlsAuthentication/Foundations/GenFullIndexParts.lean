module

public import TlsAuthentication.Foundations.GenFullIndexSchedule
public import TlsAuthentication.Foundations.GenFullIndexReplay
public import TlsAuthentication.Foundations.GenExecReplay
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
# First host read in a captured execution

Strengthen the construction of draw receipts from the logged path
with the first part that consumes a host byte. The same receipts
witness the trace, the meter and the concrete host execution.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment Foundations
open Foundations.Generator (Served Receipt receipts volume events)
open Foundations.Generator.Machine (firstCall firstUse firstUse_replay firstCall_step passive_counts)

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω}

public theorem indexed_parts {i : Nat} {s last : State} {xs : List (Call × Result)}
    {p : Plan Call Result World} {w : World} {t : Trace}
    (clock : ∀ j, d.host ω j .clock 0 / 10^9 = (d.publicInput ω).epoch)
    (path : Branch p xs w) (limit : stepBudget (spec d.address) (d.host ω) d.limits p i s)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (prev : Possible Total (core s)) (live : last.stage ≠ .failed)
    (logged : Logged (instrument actual) d.address (d.host ω) i s xs last t) :
    ∃ rs, rs.map Receipt.event = events t ∧ rs.length + volume rs = Meter.charges t ∧
      firstUse ⟨d.address,(d.publicInput ω).epoch⟩ s.rng rs =
        firstCall d.address (d.publicInput ω).epoch p i s ∧
      ∀ j, j ≤ i → ∀ used, Served d ω s.rng j used rs last.rng := by
  induction logged generalizing p with
  | nil => cases path; exact ⟨[],rfl,rfl,rfl,fun _ _ _ => .nil⟩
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
      obtain ⟨tail,action,charge,idx,post⟩ := ih path remaining nextCmd reachable live
      refine ⟨receipts (i+1) chunk ++ tail,?_,?_,?_⟩
      · rw [List.map_append,Generator.receipts_events,action,Generator.events_append]
      · have front := Generator.charge_eq (i+1) chunk
        simp only [List.length_append,volume,Meter.charges,List.map_append,List.sum_append] at front charge ⊢
        omega
      rw [firstCall_step (q := c) (host := d.host ω) next (clock _) prev midLive original]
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
        rw [chunkEq,connect]
        constructor
        · exact (firstUse_replay _ _ rfl counted).trans (by rw [idx]; rfl)
        intro j hj used
        have before : j < i+1 := Nat.lt_succ_of_le hj
        exact Generator.replay_part (Nat.succ_pos _) (Nat.le_of_lt before) calls
          (by rw [ite_eq_right (Nat.ne_of_gt before)];rfl) counted fits post
      · have empty := active connect
        rw [empty] at random ⊢
        have same : s.rng = mid.rng := Option.some.inj (show some s.rng = some mid.rng from random)
        rw [same,passive_counts d.address s c _ connect,ite_eq_left (by rfl)]
        exact ⟨idx,fun j hj used => post j (Nat.le_succ_of_le hj) used⟩

end TlsAuthentication.Targets.Recorder
