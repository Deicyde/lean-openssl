module

public import TlsAuthentication.Foundations.ReplayClient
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
# Locating the first public draw on the real adaptive API path

The host part is derived from the actual branch. Calls before the
first nonempty chunk leave the initialized random generator unchanged.
No assumption is made that the first command was a connect.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment

@[expose] public def AtFirstDraw (addr : Vector UInt8 4) (host : Spec.Host) (l : Limits)
    (rng : Rng) (bytes : Bytes) : Prop :=
  ∃ (k : Nat) (s mid : State) (reply : Result) (tail : Trace),
    0 < k ∧ k ≤ l.rounds ∧ s.rng = rng ∧ Possible Total (core s) ∧
      s.stage ≠ .failed ∧ mid.stage ≠ .failed ∧
      (Spec.TlsConn.step addr s .connect).run.run (host k) = .done (mid,reply) ∧
      spent addr s (host k) .randomByte ≤ l.bytesPerPart ∧
      actual addr s (host k) = .action (.draw .publicDrbg 32) bytes :: tail

public theorem locate_first {addr : Vector UInt8 4} {host : Spec.Host} {l : Limits}
    {i : Nat} {s last : State} {xs : List (Call × Result)}
    {p : Plan Call Result World} {w : World} {t tail : Trace} {bytes : Bytes}
    (path : Branch p xs w) (limit : stepBudget (spec addr) host l p i s)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (prev : Possible Total (core s)) (live : last.stage ≠ .failed)
    (logged : Logged (instrument actual) addr host i s xs last t)
    (first : t = .action (.draw .publicDrbg 32) bytes :: tail) :
    AtFirstDraw addr host l s.rng bytes := by
  induction logged generalizing p with
  | nil => contradiction
  | @cons i s q r mid chunk later last rest original traced _ _ random active more ih =>
    cases path with
    | @ask _ next _ _ _ path =>
      obtain ⟨c,rfl⟩ := cmds q List.mem_cons_self
      have nextCmd := fun q (m : q ∈ later.map Prod.fst) => cmds q (List.mem_cons_of_mem _ m)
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
        rw [same]
        obtain ⟨cfg,past,raw,out,prior⟩ := prev
        obtain ⟨_,_,_,_,_,_,_,_,_,_,post⟩ := advance (actual_advances addr cfg) c
          (s := s) (host := host) (i := i) prior original midLive
        exact ih path remaining nextCmd ⟨cfg,_,_,_,post⟩ live first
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
        exact ⟨i+1,s,mid,r,steps,Nat.succ_pos _,calls,rfl,prev,alive,midLive,original,fits,
          chunkEq.symm.trans (congrArg (fun a => a :: steps) head)⟩

public theorem captured_first {addr : Vector UInt8 4} {l : Limits} {x : Sample}
    {v : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight}
    (limit : usesBudget (spec addr) x.input l)
    (done : Composition.execute (spec addr) x.input = .done v)
    (cap : Captured (instrument actual) addr x v last t b w) :
    ∃ s, (setup addr x.config).run.run (x.host 0) = .done s ∧
      AtFirstDraw addr x.host l s.rng (Foundations.Origins.firstRandom b) := by
  obtain ⟨_,connected,⟨s,init,logged⟩,_,_,_,checked,_⟩ := cap
  obtain ⟨tail,first⟩ := Foundations.Origins.ideal_first_draw checked
  obtain ⟨_,remaining⟩ := Foundations.ReplayHost.start_congr (b := x.host)
    (plan := x.schedule.plan []) limit init (fun _ _ => rfl) rfl
  have cmds := Bridge.schedule_calls (p := x.schedule) (past := []) (execute_iff.mp done).1
  have live : last.stage ≠ .failed := by rw [connected]; intro bad; cases bad
  refine ⟨s,init,locate_first (execute_iff.mp done).1 remaining cmds ?_ live logged first⟩
  obtain ⟨rng,rfl⟩ := started (x := x) init
  exact ⟨x.config,[],[],[],init_total _ rng⟩

end TlsAuthentication.Targets.Recorder
