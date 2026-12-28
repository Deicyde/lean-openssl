module

public import TlsAuthentication.Foundations.FullRecording
public import TlsAuthentication.Foundations.ReplayPassive
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-!
# Agreement on the finite host grid suffices for the adaptive client

Only the first run needs a cost certificate. At each live call the
recorded successor forces the other execution down the same branch.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment

variable {addr : Vector UInt8 4} {a b : Spec.Host} {l : Limits}
  {s last other : State} {i : Nat} {xs ys : List (Call × Result)} {t u : Trace}
  {p : Plan Call Result World} {w w' : World}

private theorem logged_plays (h : Logged (instrument actual) addr a i s xs last t) :
    Plays (spec addr) a i s (xs.map Prod.fst) (xs.map Prod.snd) last := by
  induction h with
  | nil => exact .nil
  | cons step _ _ _ _ _ _ ih => exact .cons step ih

private theorem equal_stamp {mid : State} {r : Result} {q : Command}
    (prev : Possible Total (core s)) (live : mid.stage ≠ .failed)
    (run : stepAt (spec addr) a i s q.call = .done (mid,r))
    (time : a (i+1) .clock 0 / 10^9 = b (i+1) .clock 0 / 10^9)
    (same : ∀ j, j < ((Spec.TlsConn.step addr s q.call).run.runFrom (a (i+1))
      (fun _ => 0)).2 .randomByte → a (i+1) .randomByte j = b (i+1) .randomByte j) :
    (instrument actual).step addr s q.call (a (i+1)) =
      (instrument actual).step addr s q.call (b (i+1)) := by
  have first := stamped (log := actual) (addr := addr) (s := s) (q := q.call)
    (ans := a (i+1)) run
  rw [first]
  by_cases conn : q = .connect
  · subst q
    obtain ⟨ok,ct⟩ := shift_connect prev (previous_alive .connect run live) live run time same
    rw [Command.call, stamped (log := actual) (q := .connect) ok]
    simp only [↓reduceIte,actual,causal_congr ct time same]
  · have no : q.call ≠ .connect := by cases q <;> simp_all only [Command.call, ne_eq,
      reduceCtorEq, not_false_eq_true,not_true_eq_false]
    have ok := (passive_same addr s q conn (a (i+1)) (b (i+1))).symm.trans run
    rw [stamped (log := actual) ok, ite_eq_right no, ite_eq_right no]

public theorem replay_log
    (time : ∀ k, a k .clock 0 / 10^9 = b k .clock 0 / 10^9)
    (grid : ∀ k, k < l.rounds + 1 → ∀ j, j < l.bytesPerPart →
      a k .randomByte j = b k .randomByte j)
    (path : Branch p xs w) (path' : Branch p ys w')
    (limit : stepBudget (spec addr) a l p i s)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (prev : Possible Total (core s)) (live : last.stage ≠ .failed)
    (first : Logged (instrument actual) addr a i s xs last t)
    (second : Logged (instrument actual) addr b i s ys other u) :
    last = other ∧ xs = ys ∧ w = w' ∧ t = u := by
  induction first generalizing p ys other u with
  | nil =>
    cases path
    cases path'
    cases second
    exact ⟨rfl,rfl,rfl,rfl⟩
  | @cons i s q r mid chunk tail last rest original traced _ _ _ _ more ih =>
    cases path with
    | @ask _ next _ _ _ path =>
      cases path' with
      | ask path' =>
        cases second with
        | cons _ traced' _ _ _ _ more' =>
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
          have stamp := equal_stamp (a := a) (b := b) (i := i) (q := c)
            prev midLive original (time _) (fun j lt => grid _ (Nat.succ_lt_succ calls) _
              (Nat.lt_of_lt_of_le lt bytes))
          rw [traced,traced'] at stamp
          cases stamp
          obtain ⟨cfg,past,raw,out,prior⟩ := prev
          obtain ⟨_,_,_,_,_,_,_,_,_,_,post⟩ := advance (actual_advances addr cfg) c
            (s := s) (host := a) (i := i) prior original midLive
          obtain ⟨rfl,rfl,rfl,rfl⟩ := ih path path' remaining later
            ⟨cfg,_,_,_,post⟩ live more'
          exact ⟨rfl,rfl,rfl,rfl⟩

end TlsAuthentication.Targets.Recorder
