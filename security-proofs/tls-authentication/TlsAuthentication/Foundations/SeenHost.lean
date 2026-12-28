module

public import TlsAuthentication.Foundations.AnnotateConnect
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Targets.Client
import all tls.Connection
import all HostComp
import all Partial

/-! # Extensionality on exactly the answers consumed by one call -/

namespace TlsAuthentication.Foundations.ReplayHost
open Spec Spec.TlsConn Targets.Recorder

variable {α : Type} {a b : Answers} {n m : Count}

public theorem monotone (p : HostComp α) (a : Answers) (n : Count) (op : HostOp) :
    n op ≤ (p.runFrom a n).2 op := by
  induction p generalizing n with
  | pure => exact Nat.le_refl _
  | call o next ih =>
    rw [HostComp.runFrom]
    refine Nat.le_trans ?_ (ih _ _)
    split
    · subst op; exact Nat.le_succ _
    · exact Nat.le_refl _

/-- No property of answers outside the consumed interval is required. -/
public theorem congr_run {p : HostComp α} {z : α} (hit : p.runFrom a n = (z,m))
    (agree : ∀ o i, n o ≤ i → i < m o → a o i = b o i) :
    p.runFrom b n = (z,m) := by
  induction p generalizing n with
  | pure => exact hit
  | call o next ih =>
    rw [HostComp.runFrom] at hit ⊢
    let k : Count := fun j => if j = o then n o + 1 else n j
    have le (op : HostOp) : k op ≤ m op := by
      have h := monotone (next (a o (n o))) a k op
      rw [show (next (a o (n o))).runFrom a k = (z,m) from hit] at h
      exact h
    have lt : n o < m o := by
      have h := le o
      simp only [k, ↓reduceIte] at h
      exact h
    rw [← agree o _ (Nat.le_refl _) lt]
    refine ih _ hit ?_
    intro j i lo hi
    have small : n j ≤ k j := by
      unfold k; split
      · subst j; exact Nat.le_succ _
      · exact Nat.le_refl _
    exact agree j i (Nat.le_trans small lo) hi

public theorem random_congr {p : HostComp α} {z : α} (hit : p.runFrom a n = (z,m))
    (clock : m .clock = n .clock)
    (bytes : ∀ i, i < m .randomByte → a .randomByte i = b .randomByte i) :
    p.runFrom b n = (z,m) := by
  apply congr_run hit
  rintro (_|_) i lo hi
  · exact bytes i hi
  · rw [clock] at hi; exact (Nat.not_le_of_gt hi lo).elim

private theorem only_clock {p : HostComp α} (h : ByteOnly p) (a : Answers) (n : Count) :
    (p.runFrom a n).2 .clock = n .clock := by
  induction h generalizing n with
  | pure => rfl
  | call _ ih =>
    rw [HostComp.runFrom, ih]
    rfl

public theorem replay_clock {env : Env} {g : Rng} {xs : TlsAuthentication.Trace}
    {out : Option Rng} (h : (replayDraws env g xs).runFrom a n = (out,m)) :
    m .clock = n .clock := by
  have eq := only_clock (replay_bytes env g xs) a n
  rw [h] at eq
  exact eq

private def rest (addr : Vector UInt8 4) (s : State) (q : Call) (now : Nat) :
    PartialComp (State × Result) := do
  let (result, st) ← ((Spec.TlsConn.execute q).run ⟨addr,now⟩).run s
  return (st,result)

private theorem after_time (addr : Vector UInt8 4) (s : State) (q : Call) (ans : Answers) :
    (Spec.TlsConn.step addr s q).run.runFrom ans (fun _ => 0) =
      (rest addr s q (ans .clock 0 / 10^9)).run.runFrom ans beginCounts := by rfl

public theorem step_congr {addr : Vector UInt8 4} {s : State} {q : Call} {z : Partial (State × Result)}
    (hit : (Spec.TlsConn.step addr s q).run.runFrom a (fun _ => 0) = (z,m))
    (clock : m .clock = beginCounts .clock)
    (time : a .clock 0 / 10^9 = b .clock 0 / 10^9)
    (bytes : ∀ i, i < m .randomByte → a .randomByte i = b .randomByte i) :
    (Spec.TlsConn.step addr s q).run.runFrom b (fun _ => 0) = (z,m) := by
  rw [after_time, time] at hit
  rw [after_time]
  exact random_congr hit clock bytes

end TlsAuthentication.Foundations.ReplayHost
