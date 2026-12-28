module

public import TlsAuthentication.Foundations.Causal
import all TlsAuthentication.Foundations.Causal
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Connect
import all tls.Connection
import all tls.Random
import all HostComp
import all Partial

/-!
# The first recorded draw belongs to the actual connect call

Recover the host counters for the causal annotation, then compare the
first draw with the complete replay. A clock read performed before the
draws affects neither their values nor the number of random bytes used.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn Foundations.ReplayHost

variable {addr : Vector UInt8 4} {ans : Answers} {s t : State} {reply : Result}

attribute [local irreducible] Rng.draw

/-- Count agreement for the chosen chunk, now on the untrimmed host. -/
public theorem causal_replay_count (possible : Possible Total (core s))
    (alive : s.stage ≠ .failed) (live : t.stage ≠ .failed)
    (run : (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply)) :
    (replayDraws ⟨addr, ans .clock 0 / 10^9⟩ s.rng (causal addr s ans)).runFrom
      ans beginCounts = (some t.rng, spent addr s ans) := by
  let k := spent addr s ans .randomByte
  let other := trim ans k
  have agree (i : Nat) (lt : i < k) : ans .randomByte i = other .randomByte i := by
    simp only [other, trim, lt, ↓reduceIte]
  have time : other .clock 0 / 10^9 = ans .clock 0 / 10^9 := trim_now ans k
  obtain ⟨next, counts⟩ := shift_connect possible alive live run time.symm agree
  obtain ⟨cfg, past, raw, out, history⟩ := possible
  have replay := (Classical.choose_spec (exists_chunk addr s other)
    t reply cfg past raw out alive history next live).2.2.1
  change (replayDraws ⟨addr, other .clock 0 / 10^9⟩ s.rng (causal addr s ans)).runFrom
    other beginCounts = (some t.rng, spent addr s other) at replay
  rw [time, counts] at replay
  exact random_congr replay (replay_clock replay) (fun i lt => (agree i lt).symm)

private theorem ByteOnly.random_count {α : Type} {p : HostComp α} (only : ByteOnly p)
    (a : Answers) {n m : Count} (same : n .randomByte = m .randomByte) :
    (p.runFrom a n).2 .randomByte = (p.runFrom a m).2 .randomByte := by
  induction only generalizing n m with
  | pure => exact same
  | call _ ih =>
    rw [HostComp.runFrom, HostComp.runFrom, same]
    exact ih _ (by simp)

/-- If the causal chunk begins with the first ClientHello draw, that
draw succeeds on the caller's original host and is within this call's
meter. No statement about another call's host tape is used. -/
public theorem first_draw_count {nonce : Bytes} {rest : Trace}
    (possible : Possible Total (core s))
    (alive : s.stage ≠ .failed) (live : t.stage ≠ .failed)
    (run : (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply))
    (first : causal addr s ans = .action (.draw .publicDrbg 32) nonce :: rest) :
    ∃ g count, (s.rng.draw ⟨addr, ans .clock 0 / 10^9⟩ .publicDrbg 32).run.runFrom
      ans (fun _ => 0) = (some (nonce,g), count) ∧
      count .randomByte ≤ spent addr s ans .randomByte := by
  let env : Env := ⟨addr, ans .clock 0 / 10^9⟩
  let p := (s.rng.draw env .publicDrbg 32).run
  have bytes : ByteOnly p := draw_bytes env s.rng .publicDrbg 32
  have replay := causal_replay_count possible alive live run
  rw [first, replayDraws, Connect.host_bind] at replay
  split at replay
  · rename_i bs g found
    split at replay
    · rename_i same
      have last := monotone (replayDraws env g rest) ans (p.runFrom ans beginCounts).2 .randomByte
      change (replayDraws env g rest).runFrom ans (p.runFrom ans beginCounts).2 =
        (some t.rng, spent addr s ans) at replay
      rw [replay] at last
      refine ⟨g, (p.runFrom ans (fun _ => 0)).2, Prod.ext ?_ rfl, ?_⟩
      · exact (bytes.counters ans (n := fun _ => 0) (m := beginCounts) rfl).trans
          (found.trans (by rw [same]))
      · exact Nat.le_trans (Nat.le_of_eq
          (bytes.random_count ans (n := fun _ => 0) (m := beginCounts) rfl)) last
    · cases replay
  · cases replay

end TlsAuthentication.Targets.Recorder
