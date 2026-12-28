module

public import TlsAuthentication.Foundations.SeenHost
public import TlsAuthentication.Foundations.TrackContinue
public import TlsAuthentication.Foundations.ShapeDrain
import all tls.Connection
import all HostComp
import all Partial

/-!
# A recorder determined by the consumed answers

Per-call choice is made on a canonical copy of the actual input. The
copy contains just the time in seconds and the bytes requested by this
call. Arbitrary answers outside that interval cannot select a new trace.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn Foundations.ReplayHost

variable {addr : Vector UInt8 4} {a b : Answers} {s t : State} {reply : Result}

@[expose] public def spent (addr : Vector UInt8 4) (s : State) (a : Answers) : Count :=
  ((Spec.TlsConn.step addr s .connect).run.runFrom a (fun _ => 0)).2

@[expose] public def trim (a : Answers) (k : Nat) : Answers
  | .randomByte, i => if i < k then a .randomByte i else 0
  | .clock, _ => a .clock 0 / 10^9 * 10^9

private theorem trim_now (a : Answers) (k : Nat) :
    trim a k .clock 0 / 10^9 = a .clock 0 / 10^9 := by
  exact Nat.mul_div_cancel _ (by decide : 0 < 10^9)

private theorem trim_eq {k : Nat} (time : a .clock 0 / 10^9 = b .clock 0 / 10^9)
    (agree : ∀ i, i < k → a .randomByte i = b .randomByte i) : trim a k = trim b k := by
  funext op i
  cases op with
  | clock => simp only [trim,time]
  | randomByte =>
    simp only [trim]
    split
    · exact agree i ‹_›
    · rfl

private theorem exists_chunk (addr : Vector UInt8 4) (s : State) (a : Answers) :
    ∃ chunk, CountedSummary addr s a chunk :=
  summarize (fun pre run => continue_effect drain_effect pre run) addr s a

/-- A live connect reads the time once. All later host interactions in
the call have the same counters as replaying the recorded draws. -/
public theorem spent_clock (possible : Possible Total (core s))
    (alive : s.stage ≠ .failed) (live : t.stage ≠ .failed)
    (run : (Spec.TlsConn.step addr s .connect).run.run a = .done (t,reply)) :
    spent addr s a .clock = beginCounts .clock := by
  obtain ⟨cfg,x,u,v,h⟩ := possible
  obtain ⟨chunk,ok⟩ := exists_chunk addr s a
  exact replay_clock (ok _ _ _ _ _ _ alive h run live).2.2.1

/-- The post-state, result and counters agree on any other host supplying
the consumed inputs. The second host need not have a prior run. -/
public theorem shift_connect (possible : Possible Total (core s))
    (alive : s.stage ≠ .failed) (live : t.stage ≠ .failed)
    (run : (Spec.TlsConn.step addr s .connect).run.run a = .done (t,reply))
    (time : a .clock 0 / 10^9 = b .clock 0 / 10^9)
    (agree : ∀ i, i < spent addr s a .randomByte → a .randomByte i = b .randomByte i) :
    (Spec.TlsConn.step addr s .connect).run.run b = .done (t,reply) ∧
    spent addr s b = spent addr s a := by
  have eq : (Spec.TlsConn.step addr s .connect).run.runFrom a (fun _ => 0) =
      (.done (t,reply),spent addr s a) := Prod.ext run rfl
  have next := step_congr eq (spent_clock possible alive live run) time agree
  exact ⟨congrArg Prod.fst next, show spent addr s b = spent addr s a from
    (congrArg (fun pair => pair.2) next : ((Spec.TlsConn.step addr s .connect).run.runFrom b (fun _ => 0)).2 = spent addr s a)⟩

public noncomputable def causal : Annotation := fun addr s a =>
  Classical.choose (exists_chunk addr s (trim a (spent addr s a .randomByte)))

public theorem causal_congr (count : spent addr s b = spent addr s a)
    (time : a .clock 0 / 10^9 = b .clock 0 / 10^9)
    (agree : ∀ i, i < spent addr s a .randomByte → a .randomByte i = b .randomByte i) :
    causal addr s a = causal addr s b := by
  apply congrArg (fun v => Classical.choose (exists_chunk addr s v))
  rw [count, trim_eq time agree]

public theorem causal_advances (addr : Vector UInt8 4) (cfg : Config) :
    Advances addr causal (Total cfg) := by
  intro s t reply ans past raw out alive history run live
  let k := spent addr s ans .randomByte
  let other := trim ans k
  have same (i : Nat) (lt : i < k) : ans .randomByte i = other .randomByte i := by
    simp only [other,trim,lt,↓reduceIte]
  have time := trim_now ans k
  obtain ⟨next,counts⟩ := shift_connect ⟨cfg,past,raw,out,history⟩ alive live run time.symm same
  obtain ⟨events,clock,random,rest⟩ := Classical.choose_spec (exists_chunk addr s other)
    t reply cfg past raw out alive history next live
  change (replayDraws ⟨addr, other .clock 0 / 10^9⟩ s.rng (causal addr s ans)).runFrom
    other beginCounts = (some t.rng, spent addr s other) at random
  have instant : other .clock 0 / 10^9 = ans .clock 0 / 10^9 := time
  rw [instant,counts] at random
  have replay := random_congr (b := ans) random (replay_clock random) (fun i lt => (same i lt).symm)
  refine ⟨events, fun n mem => (clock n mem).trans instant, ?_, rest⟩
  exact (replay_count_eq _ _ _ ans (n := fun _ => 0) (m := beginCounts) rfl).trans
    (congrArg Prod.fst replay)

end TlsAuthentication.Targets.Recorder
