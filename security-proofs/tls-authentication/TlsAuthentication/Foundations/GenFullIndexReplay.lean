module

public import TlsAuthentication.Foundations.GenFullIndexCore
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Connect
import all tls.Random
import all HostComp

/-! # Linking consumption in one recorded connect to its draw receipts -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Spec.TlsConn Recorder

variable {env : Spec.TlsConn.Env} {host : Spec.Answers} {g mid : Rng}
  {start stop : Recorder.Count} {t : Trace}

attribute [local irreducible] Rng.draw

public theorem firstUse_replay (k : Nat) (xs : List Receipt)
    (zero : start .randomByte = 0)
    (ok : (replayDraws env g t).runFrom host start = (some mid,stop)) :
    firstUse env g (receipts k t ++ xs) =
      if stop .randomByte = 0 then firstUse env mid xs else k := by
  induction t generalizing g start with
  | nil =>
    have same : g = mid := Option.some.inj (Prod.mk.inj ok).1
    have endCount : start = stop := (Prod.mk.inj ok).2
    rw [same,← endCount,ite_eq_left zero]
    rfl
  | cons a t ih =>
    cases a with
    | incoming => exact ih zero ok
    | action op reply =>
      cases op <;> try exact ih zero ok
      rename_i src n
      let p := (g.draw env src n).run
      rw [replayDraws,Connect.host_bind] at ok
      split at ok
      · rename_i bs next draw
        split at ok
        · rename_i same
          let m := (p.runFrom host start).2
          have rest : (replayDraws env next t).runFrom host m = (some mid,stop) := ok
          have hit : p.runFrom host start = (some (reply,next),m) :=
            Prod.ext (draw.trans (by rw [same])) rfl
          let x : Receipt := ⟨k,src,n,reply⟩
          change firstUse env g (x :: (receipts k t ++ xs)) = _
          by_cases quiet : m .randomByte = 0
          · rw [firstUse_cons_quiet (x := x) (draw_pure hit (quiet.trans zero.symm))]
            exact ih quiet rest
          have lower := ReplayHost.monotone (replayDraws env next t) host m .randomByte
          rw [rest] at lower
          have nz : stop .randomByte ≠ 0 := fun zero => quiet (Nat.eq_zero_of_le_zero
            (Nat.le_trans lower (Nat.le_of_eq zero)))
          rw [ite_eq_right nz,firstUse]
          split
          · rename_i _ _ pure
            change p = .pure _ at pure
            rw [pure,Spec.HostComp.runFrom] at hit
            exact (quiet ((congrFun (Prod.mk.inj hit).2.symm .randomByte).trans zero)).elim
          · rfl
        · cases ok
      · cases ok

end TlsAuthentication.Foundations.Generator.Machine
