module

public import TlsAuthentication.Foundations.DrawClosed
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

/-! # First generator part from the schedule alone

The transcript and host answers are absent from the selector. The
initial results of passive commands are computed before any connect.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment

open Witness

@[expose] public def beforeResult : Call → Result
  | .bioWrite bs => .ret bs.length
  | .bioRead 0 => .retBytes 0 []
  | .bioRead (_+1) => .retBytes (-1) []
  | .getError ret => .ret (if 0 < ret then 0 else 5)
  | _ => .ret (-1)

@[expose] public def firstPart : Plan Call Result World → Nat → Nat
  | .stop _, _ => 0
  | .ask q next, i =>
    if q = .connect then i+1 else firstPart (next (beforeResult q)) (i+1)

private theorem beforeReply {addr : Vector UInt8 4} {host : Spec.Host} {i : Nat}
    {s t : State} {r : Result} {cfg : Config} (q : Command)
    (initial : core s = {cfg, rng := s.rng}) (empty : s.transport.output = [])
    (other : q.call ≠ .connect)
    (run : stepAt (spec addr) host i s q.call = .done (t,r)) : beforeResult q.call = r := by
  cases q with
  | connect => exact (other rfl).elim
  | feed bs => rw [Command.call,Bio.feed] at run; cases run; rfl
  | drain n =>
    rw [Command.call] at run
    cases n with
    | zero => rw [Bio.drain_zero] at run; cases run; rfl
    | succ n => rw [Bio.read_empty _ _ _ _ _ empty] at run; cases run; rfl
  | getError ret =>
    have eq : stepAt (spec addr) host i s (.getError ret) =
        .done (s, .ret (errorCode s ret)) := rfl
    rw [Command.call,eq] at run
    cases run
    have st : s.status = {} := congrArg State.status initial
    have al : s.alerts = {} := congrArg State.alerts initial
    simp [Command.call,beforeResult,errorCode,State.receivedClose,st,al]

@[expose] public def DrawAtPart (addr : Vector UInt8 4) (host : Spec.Host) (l : Limits)
    (rng : Rng) (bytes : Bytes) (k : Nat) : Prop :=
  ∃ (s mid : State) (reply : Result) (tail : Trace),
    0 < k ∧ k ≤ l.rounds ∧ s.rng = rng ∧ Possible Total (core s) ∧
      s.stage ≠ .failed ∧ mid.stage ≠ .failed ∧
      (Spec.TlsConn.step addr s .connect).run.run (host k) = .done (mid,reply) ∧
      spent addr s (host k) .randomByte ≤ l.bytesPerPart ∧
      actual addr s (host k) = .action (.draw .publicDrbg 32) bytes :: tail

private theorem locate_part {addr : Vector UInt8 4} {host : Spec.Host} {l : Limits}
    {i : Nat} {s last : State} {xs : List (Call × Result)}
    {p : Plan Call Result World} {w : World} {t tail : Trace} {bytes : Bytes}
    (path : Branch p xs w) (limit : stepBudget (spec addr) host l p i s)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (cfg : Config) (init : core s = {cfg, rng := s.rng}) (empty : s.transport.output = [])
    (connected : last.stage = .connected)
    (logged : Logged (instrument actual) addr host i s xs last t)
    (first : t = .action (.draw .publicDrbg 32) bytes :: tail) :
    DrawAtPart addr host l s.rng bytes (firstPart p i) := by
  induction logged generalizing p with
  | nil => contradiction
  | @cons i s q r mid chunk later last rest original traced _ _ random active more ih =>
    cases path with
    | @ask _ next _ _ _ path =>
      obtain ⟨c,rfl⟩ := cmds q List.mem_cons_self
      have nextCmd := fun q (m : q ∈ later.map Prod.fst) => cmds q (List.mem_cons_of_mem _ m)
      have live : last.stage ≠ .failed := by rw [connected]; intro bad; cases bad
      have before : Tracked cfg (core s) [] [] [] := by
        rw [init]
        exact ⟨rfl,rfl,Written.start,show [] = ([] : Trace) ∧ Receipt [] none [] [] from ⟨rfl,.start⟩⟩
      have prev : Possible Total (core s) := ⟨cfg,[],[],[],.inl before⟩
      have midLive := plays_alive (logged_plays more) nextCmd live
      let n := ((spec addr).step s c.call).run.runFrom (host (i+1)) (fun _ => 0)
      have eq : ((spec addr).step s c.call).run.runFrom (host (i+1)) (fun _ => 0) =
          (.done (mid,r),n.2) := Prod.ext original rfl
      erw [stepBudget.eq_def (spec addr) host l (.ask c.call next) i s] at limit
      dsimp only at limit
      erw [eq] at limit
      obtain ⟨calls,fits,remaining⟩ := limit
      cases chunk with
      | nil =>
        have same : s.rng = mid.rng := Option.some.inj (show some s.rng = some mid.rng from random)
        have other : c.call ≠ .connect := by
          intro conn
          have marked := stamped (log := actual) (addr := addr) (s := s) (q := c.call)
            (ans := host (i+1)) original
          rw [traced,ite_eq_left conn] at marked
          rw [conn] at original
          exact start_chunk (addr := addr) (ans := host (i+1)) before original midLive
            (open_before_accept nextCmd connected more) (Prod.mk.inj (Spec.Partial.done.inj marked)).2.symm
        obtain ⟨coreEq,_,out⟩ := passive c other original
        have empty' := (List.append_eq_nil_iff.mp (out.trans empty)).2
        have init' : core mid = {cfg, rng := mid.rng} := by rw [coreEq,init,same]
        rw [firstPart,ite_eq_right other,beforeReply c init empty other original,same]
        exact ih path remaining nextCmd init' empty' connected first
      | cons step steps =>
        have connect : c.call = .connect := by
          apply Classical.byContradiction
          intro notConn
          exact List.cons_ne_nil _ _ (active notConn)
        have alive := previous_alive (addr := addr) (host := host) (i := i) (s := s) c original midLive
        have marked := stamped (log := actual) (addr := addr) (s := s) (q := c.call)
          (ans := host (i+1)) original
        rw [traced,ite_eq_left connect] at marked
        have chunkEq := (Prod.mk.inj (Spec.Partial.done.inj marked)).2
        have head := (List.cons.inj first).1
        rw [connect] at original
        change ((spec addr).step s c.call |>.run.runFrom (host (i+1)) (fun _ => 0)).2 .randomByte
          ≤ l.bytesPerPart at fits
        rw [connect] at fits
        rw [firstPart,ite_eq_left connect]
        exact ⟨s,mid,r,steps,Nat.succ_pos _,calls,rfl,prev,alive,midLive,original,fits,
          chunkEq.symm.trans (congrArg (fun a => a :: steps) head)⟩

public theorem captured_part {addr : Vector UInt8 4} {l : Limits} {x : Sample}
    {v : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight}
    (limit : usesBudget (spec addr) x.input l)
    (done : Composition.execute (spec addr) x.input = .done v)
    (cap : Captured (instrument actual) addr x v last t b w) :
    ∃ s, (setup addr x.config).run.run (x.host 0) = .done s ∧
      DrawAtPart addr x.host l s.rng (Foundations.Origins.firstRandom b) (firstPart (x.schedule.plan []) 0) := by
  obtain ⟨_,connected,⟨s,init,logged⟩,_,_,_,checked,_⟩ := cap
  obtain ⟨tail,first⟩ := Foundations.Origins.ideal_first_draw checked
  obtain ⟨_,remaining⟩ := Foundations.ReplayHost.start_congr (b := x.host)
    (plan := x.schedule.plan []) limit init (fun _ _ => rfl) rfl
  have cmds := Bridge.schedule_calls (p := x.schedule) (past := []) (execute_iff.mp done).1
  obtain ⟨rng,rfl⟩ := started (x := x) init
  exact ⟨_,init,locate_part (execute_iff.mp done).1 remaining cmds x.config rfl rfl connected logged first⟩

end TlsAuthentication.Targets.Recorder
