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

public import TlsAuthentication.Foundations.DrawPart
public import TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.Foundations.DrawPart
import all TlsAuthentication.Foundations.FullRecording
import all tls.ClientComp

/-! # All initial generator draws share one host part

Passive API calls leave the initial core intact. The first connect cannot
yield midway through the series of draws. A live suspension must resume
with a peer message, and a complete run has no steps left.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment Witness

private theorem remaining_run {p q : ClientComp Unit} {chunk rest : Trace}
    (steps : Follows p chunk q) (run : Runs p (chunk ++ rest) () []) :
    Runs q rest () [] := by
  induction steps with
  | stop => exact run
  | recv _ _ _ ih => cases run with | recv _ _ h => exact ih h
  | act _ _ ih => cases run with | act _ h => exact ih h

private theorem end_of_run {p : ClientComp Unit} {chunk rest : Trace}
    (steps : Runs p chunk () []) (run : Runs p (chunk ++ rest) () []) : rest = [] := by
  obtain ⟨q,h,u⟩ := Runs.split (pre := chunk) (tail := []) (by simpa using steps : Runs p (chunk ++ []) () [])
  have after := remaining_run h run
  cases u
  cases after
  rfl

private theorem keep_draws {chunk rest : Trace} {draws : List Progress.Reply}
    (pref : draws.map Progress.event <+: chunk ++ rest)
    (boundary : rest = [] ∨ ∃ m t, rest = .incoming m :: t) :
    draws.map Progress.event <+: chunk := by
  obtain ⟨tail,eq⟩ := pref
  rcases List.append_eq_append_iff.mp eq with ⟨more,a,_⟩ | ⟨more,a,b⟩
  · exact ⟨more,a.symm⟩
  cases more with
  | nil => rw [a,List.append_nil]; exact List.prefix_rfl
  | cons hd tl =>
    rcases boundary with rfl | ⟨m,t,rfl⟩
    · simp at b
    have mem : Step.incoming m ∈ draws.map Progress.event := by
      rw [a]
      apply List.mem_append_right
      simp at b
      simp [b.1]
    obtain ⟨_,_,bad⟩ := List.mem_map.mp mem
    cases bad

@[expose] public def OfferAtPart (addr : Vector UInt8 4) (host : Spec.Host) (l : Limits)
    (rng : Rng) (draws : List Progress.Reply) (k : Nat) : Prop :=
  ∃ (s mid : State) (reply : Result),
    0 < k ∧ k ≤ l.rounds ∧ s.rng = rng ∧ Possible Total (core s) ∧
      s.stage ≠ .failed ∧ mid.stage ≠ .failed ∧
      (Spec.TlsConn.step addr s .connect).run.run (host k) = .done (mid,reply) ∧
      spent addr s (host k) .randomByte ≤ l.bytesPerPart ∧
      draws.map Progress.event <+: actual addr s (host k)

private theorem locate_offer {addr : Vector UInt8 4} {host : Spec.Host} {l : Limits}
    {i : Nat} {s last : State} {xs : List (Call × Result)}
    {p : Plan Call Result World} {w : World} {t : Trace} {draws : List Progress.Reply}
    (path : Branch p xs w) (limit : stepBudget (spec addr) host l p i s)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (cfg : Config) (init : core s = {cfg, rng := s.rng}) (empty : s.transport.output = [])
    (connected : last.stage = .connected)
    (logged : Logged (instrument actual) addr host i s xs last t)
    (run : Runs (handshake cfg) t () []) (pos : draws ≠ [])
    (pref : draws.map Progress.event <+: t) :
    OfferAtPart addr host l s.rng draws (firstPart p i) := by
  induction logged generalizing p with
  | nil => simp at pref; contradiction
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
        exact ih path remaining nextCmd init' empty' connected run pref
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
        rw [connect] at original
        change ((spec addr).step s c.call |>.run.runFrom (host (i+1)) (fun _ => 0)).2 .randomByte
          ≤ l.bytesPerPart at fits
        rw [connect] at fits
        rw [firstPart,ite_eq_left connect]
        refine ⟨s,mid,r,Nat.succ_pos _,calls,rfl,prev,alive,midLive,original,fits,?_⟩
        obtain ⟨_,_,_,_,_,_,_,post⟩ :=
          actual_advances addr cfg s mid r (host (i+1)) [] [] [] alive (.inl before) original midLive
        have phase := (post.resolve_right (open_before_accept nextCmd connected more)).phase
        rw [List.nil_append,← chunkEq] at phase
        rw [← chunkEq]
        apply keep_draws pref
        unfold Phase at phase
        cases st : (core mid).stage <;> rw [st] at phase
        · exact (connect_leaves_start before original midLive st).elim
        · have laterRun := remaining_run phase.1 run
          cases laterRun
          exact .inr ⟨_,_,rfl⟩
        · exact .inl (end_of_run phase.1 run)
        · exact phase.elim

public theorem captured_offer {addr : Vector UInt8 4} {l : Limits} {x : Sample}
    {v : Observation} {last : State} {t : Trace} {b : Wire} {w : Flight}
    {draws : List Progress.Reply} (pos : draws ≠ []) (pref : draws.map Progress.event <+: t)
    (limit : usesBudget (spec addr) x.input l)
    (done : Composition.execute (spec addr) x.input = .done v)
    (cap : Captured (instrument actual) addr x v last t b w) :
    ∃ s, (setup addr x.config).run.run (x.host 0) = .done s ∧
      OfferAtPart addr x.host l s.rng draws (firstPart (x.schedule.plan []) 0) := by
  obtain ⟨_,connected,⟨s,init,logged⟩,_,_,run,_⟩ := cap
  obtain ⟨_,remaining⟩ := Foundations.ReplayHost.start_congr (b := x.host)
    (plan := x.schedule.plan []) limit init (fun _ _ => rfl) rfl
  have cmds := Bridge.schedule_calls (p := x.schedule) (past := []) (execute_iff.mp done).1
  obtain ⟨rng,rfl⟩ := started (x := x) init
  exact ⟨_,init,locate_offer (execute_iff.mp done).1 remaining cmds x.config rfl rfl connected logged run pos pref⟩

end TlsAuthentication.Targets.Recorder
