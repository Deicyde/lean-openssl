module

public import TlsAuthentication.Foundations.GenFullCopyCore
public import TlsAuthentication.Foundations.GenFullIndex
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Foundations.OfferPart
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

/-! # A host read inside the offer occurs in the very first connect -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment Witness Foundations
open Foundations.Generator (offerRow receipts)
open Foundations.Generator.Machine (firstCall firstCall_step passive_counts firstUse firstUse_prefix firstUse_replay)

private theorem consumes_offer {addr : Vector UInt8 4} {ans : Spec.Answers} {g mid : Rng}
    {m : Count} {draws : List Progress.Reply} {t : Trace} {now : Nat}
    (consumes : 0 < firstUse ⟨addr,now⟩ g (offerRow 1 draws))
    (prefixDraws : draws.map Progress.event <+: t)
    (replay : (replayDraws ⟨addr,now⟩ g t).runFrom ans beginCounts = (some mid,m)) :
    m .randomByte ≠ 0 := by
  rintro empty
  have result := firstUse_replay 1 [] rfl replay
  rw [List.append_nil,ite_eq_left empty] at result
  obtain ⟨tail,rfl⟩ := prefixDraws
  have split : receipts 1 (draws.map Progress.event ++ tail) =
      offerRow 1 draws ++ receipts 1 tail := by
    rw [← Generator.receipt_row]
    exact List.filterMap_append
  rw [split,firstUse_prefix consumes] at result
  exact (Nat.ne_of_gt consumes) result

public theorem locate_offer_read {addr : Vector UInt8 4} {host : Spec.Host} {now : Nat}
    {i : Nat} {s last : State} {xs : List (Call × Result)}
    {p : Plan Call Result World} {w : World} {t : Trace} {draws : List Progress.Reply}
    (clock : ∀ k, host k .clock 0 / 10^9 = now) (path : Branch p xs w)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (cfg : Config) (init : core s = {cfg, rng := s.rng}) (empty : s.transport.output = [])
    (connected : last.stage = .connected)
    (logged : Logged (instrument actual) addr host i s xs last t)
    (run : Runs (handshake cfg) t () []) (pos : draws ≠ [])
    (consumes : 0 < firstUse ⟨addr,now⟩ s.rng (offerRow 1 draws))
    (pref : draws.map Progress.event <+: t) :
    firstCall addr now p i s = firstPart p i := by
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
      rw [firstCall_step (q := c) (host := host) next (clock _) prev midLive original]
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
        rw [firstPart,ite_eq_right other,beforeReply c init empty other original,
          passive_counts addr s c _ other,ite_eq_left (by rfl)]
        rw [same] at consumes
        exact ih path nextCmd init' empty' connected run consumes pref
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
        rw [firstPart,ite_eq_left connect,connect]
        have replay := causal_replay_count prev alive midLive original
        rw [clock] at replay
        apply ite_eq_right
        apply consumes_offer consumes _ replay
        obtain ⟨_,_,_,_,_,_,_,post⟩ :=
          actual_advances addr cfg s mid r (host (i+1)) [] [] [] alive (.inl before) original midLive
        have phase := (post.resolve_right (open_before_accept nextCmd connected more)).phase
        rw [List.nil_append,← chunkEq] at phase
        change draws.map Progress.event <+: actual addr s (host (i+1))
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

end TlsAuthentication.Targets.Recorder
