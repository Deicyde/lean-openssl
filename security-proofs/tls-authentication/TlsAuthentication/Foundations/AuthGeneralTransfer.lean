module

public import TlsAuthentication.Foundations.AuthGeneralCut
import all TlsAuthentication.Foundations.ReplayLog
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Targets.Environment
import all TlsAuthentication.Assembly
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# One-sided replay of the actual reference

A single successful reference run determines both the original
execution and the annotation obtained with replacement host answers.
The replacement needs to match only the clock second and the finite
grid of random bytes. There is no termination, capture, or cost
hypothesis on the replacement. The proof-level recorder `actual`
uses classical choice. This replay is not a circuit.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment

variable {addr : Vector UInt8 4} {a b : Spec.Host} {l : Limits}
  {s last : State} {i : Nat} {xs : List (Call × Result)} {t : Trace}
  {p : Plan Call Result World} {w : World}

/-- Run only the chosen branch. No log or trace is provided as input. -/
public noncomputable def scan (addr : Vector UInt8 4) (host : Spec.Host) :
    Plan Call Result World → Nat → State → Option (Trace × Bytes)
  | .stop _, _, _ => some ([],[])
  | .ask q next, k, st =>
    match (instrument actual).step addr st q (host (k+1)) with
    | .loops => none
    | .done ((st',r),here) => do
      let (steps,fed) ← scan addr host (next r) (k+1) st'
      return (here ++ steps, Foundations.feedBytes q ++ fed)

private theorem scan_ok
    (time : ∀ k, a k .clock 0 / 10^9 = b k .clock 0 / 10^9)
    (grid : ∀ k, k < l.rounds + 1 → ∀ j, j < l.bytesPerPart →
      a k .randomByte j = b k .randomByte j)
    (path : Branch p xs w)
    (limit : stepBudget (spec addr) a l p i s)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (prev : Possible Total (core s)) (live : last.stage ≠ .failed)
    (first : Logged (instrument actual) addr a i s xs last t) :
    Plays (spec addr) b i s (xs.map Prod.fst) (xs.map Prod.snd) last ∧
    scan addr b p i s = some (t,xs.flatMap fun qr => Foundations.feedBytes qr.1) := by
  induction first generalizing p with
  | nil =>
    cases path
    exact ⟨.nil,rfl⟩
  | @cons i s q r mid chunk tail last rest original traced _ _ _ _ more ih =>
    cases path with
    | @ask _ next _ _ _ path =>
      obtain ⟨c,rfl⟩ := cmds q List.mem_cons_self
      have later := fun q (m : q ∈ tail.map Prod.fst) => cmds q (List.mem_cons_of_mem _ m)
      have midLive := plays_alive (logged_plays more) later live
      let n := ((spec addr).step s c.call).run.runFrom (a (i+1)) (fun _ => 0)
      have eq : ((spec addr).step s c.call).run.runFrom (a (i+1)) (fun _ => 0) =
          (.done (mid,r),n.2) := Prod.ext original rfl
      erw [stepBudget.eq_def (spec addr) a l (.ask c.call next) i s] at limit
      dsimp only at limit
      erw [eq] at limit
      obtain ⟨calls,bytes,remaining⟩ := limit
      have stamp := (equal_stamp (a := a) (b := b) (i := i) (q := c)
        prev midLive original (time _) (fun j lt => grid _ (Nat.succ_lt_succ calls) _
          (Nat.lt_of_lt_of_le lt bytes))).symm.trans traced
      have run := instrument_erases actual addr s c.call (b (i+1))
      rw [stamp] at run
      obtain ⟨cfg,past,raw,out,prior⟩ := prev
      obtain ⟨_,_,_,_,_,_,_,_,_,_,post⟩ := advance (actual_advances addr cfg) c
        (s := s) (host := a) (i := i) prior original midLive
      obtain ⟨play,sim⟩ := ih path remaining later ⟨cfg,_,_,_,post⟩ live
      refine ⟨.cons run.symm play,?_⟩
      simp only [scan,stamp,sim,Option.bind_eq_bind,Option.bind_some,List.flatMap_cons]
      rfl

public noncomputable def reference (addr : Vector UInt8 4) (x : Sample) : Option (Trace × Bytes) :=
  match (setup addr x.config).run.run (x.host 0) with
  | .loops => none
  | .done s => scan addr x.host (x.schedule.plan []) 0 s

public theorem transfer {x y : Sample} {v : Observation} {bw : Wire} {flight : Flight}
    (cfg : x.config = y.config) (plan : x.schedule = y.schedule)
    (time : ∀ k, x.host k .clock 0 / 10^9 = y.host k .clock 0 / 10^9)
    (grid : ∀ k, k < l.rounds + 1 → ∀ j, j < l.bytesPerPart →
      x.host k .randomByte j = y.host k .randomByte j)
    (limit : usesBudget (spec addr) x.input l)
    (done : Composition.execute (spec addr) x.input = .done v)
    (cap : Captured (instrument actual) addr x v last t bw flight) :
    Composition.execute (spec addr) y.input = .done v ∧
    reference addr y = some (t,Foundations.Authority.Stream.input v) := by
  obtain ⟨⟨_,_,_,events⟩,connected,⟨start,init,log⟩,_⟩ := cap
  obtain ⟨setup',remaining⟩ := Foundations.ReplayHost.start_congr (b := y.host)
    (plan := x.schedule.plan []) limit init (grid 0 (Nat.succ_pos _)) (time 0)
  have path : Branch (x.schedule.plan []) v.log v.world := (execute_iff.mp done).1
  have cmds := Bridge.schedule_calls (p := x.schedule) (past := []) path
  have live : last.stage ≠ .failed := by rw [connected]; intro bad; cases bad
  have prior : Possible Total (core start) := by
    obtain ⟨rng,rfl⟩ := started (x := x) init
    exact ⟨x.config,[],[],[],init_total _ rng⟩
  obtain ⟨play,sim⟩ := scan_ok time grid path remaining cmds prior live log
  rw [cfg] at setup'
  rw [plan] at path sim
  refine ⟨execute_iff.mpr ⟨path,run_iff.mpr ⟨start,last,setup',play,events⟩⟩,?_⟩
  rw [reference,setup']
  exact sim

end TlsAuthentication.Targets.Recorder
