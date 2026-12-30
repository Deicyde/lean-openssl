module

public import TlsAuthentication.Foundations.GenFullIndexCore
public import TlsAuthentication.Foundations.GenExecWidth
import all TlsAuthentication.Foundations.DrawOracle
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Foundations.SeenHost
import all tls.Random
import all HostComp

/-!
# Agreement of queries at a bounded host row

If either execution finishes inside the agreed part of the row, the
entire host result is the same. When both executions overflow the row,
the oracle stops with exactly the same state and failure bit.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Spec.TlsConn

attribute [local irreducible] Rng.draw

variable {Ω S : Type} {d : Deployment Ω S} {v w : Ω}

private theorem run_inside {α : Type} {p : Spec.HostComp α} {a b : Spec.Answers}
    {start : Recorder.Count} {limit : Nat} (only : Recorder.ByteOnly p)
    (agree : ∀ j, j < limit → a .randomByte j = b .randomByte j)
    (fits : (p.runFrom a start).2 .randomByte ≤ limit) :
    p.runFrom b start = p.runFrom a start :=
  ReplayHost.random_congr (p := p) (a := a) (n := start) rfl
    (ReplayHost.only_clock only a start) (fun j hj => agree j (Nat.lt_of_lt_of_le hj fits))

private theorem run_bounded {α : Type} {p : Spec.HostComp α} {a b : Spec.Answers}
    (only : Recorder.ByteOnly p) (start : Recorder.Count)
    {limit : Nat} (agree : ∀ j, j < limit → a .randomByte j = b .randomByte j) :
    p.runFrom a start = p.runFrom b start ∨
      (p.runFrom a start).2 .randomByte > limit ∧ (p.runFrom b start).2 .randomByte > limit := by
  by_cases left : (p.runFrom a start).2 .randomByte ≤ limit
  · exact .inl (run_inside only agree left).symm
  by_cases right : (p.runFrom b start).2 .randomByte ≤ limit
  · exact .inl (run_inside only (fun j hj => (agree j hj).symm) right)
  exact .inr ⟨Nat.lt_of_not_ge left,Nat.lt_of_not_ge right⟩

public theorem query_coincides (s : Generator.State) (m : Oracle.Move)
    (epoch : (d.publicInput v).epoch = (d.publicInput w).epoch)
    (row : ∀ j, j < d.limits.bytesPerPart →
      d.host v m.index .randomByte j = d.host w m.index .randomByte j) :
    query d v false s m = query d w false s m := by
  let env := Env.mk d.address (d.publicInput w).epoch
  let src := if m.tag % 2 = 0 then RandomSource.publicDrbg else RandomSource.privateDrbg
  let p := (s.rng.draw env src m.left.length).run
  let start : Recorder.Count := fun op => if op = .randomByte then
    (if m.index = s.part then s.used else 0) else 0
  have both := run_bounded (p := p) (Recorder.draw_bytes env s.rng src m.left.length) start row
  simp only [query,Id.run,pure,Pure.pure,epoch]
  rcases both with same | ⟨left,right⟩
  · dsimp only [p,env,src,start] at same
    rw [same]
  dsimp only [p,env,src,start] at left right
  split
  · rfl
  split <;> simp only [left,right,decide_true,Bool.true_or,↓reduceIte] <;> split <;> rfl

public theorem retry_coincides (s : Generator.State) (past : Bits) (qs : List Recorder.Progress.Request)
    (epoch : (d.publicInput v).epoch = (d.publicInput w).epoch)
    (row : ∀ j, j < d.limits.bytesPerPart →
      d.host v 2 .randomByte j = d.host w 2 .randomByte j) :
    (((qs.map retryTicket).map Receipt.move).map encodeRequest).foldl (advance d v false) (s,past) =
    (((qs.map retryTicket).map Receipt.move).map encodeRequest).foldl (advance d w false) (s,past) := by
  induction qs generalizing s past with
  | nil => rfl
  | cons x qs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.foldl_cons,List.foldl_cons]
    have eq := query_coincides s (retryTicket x).move epoch row
    simp only [advance,ask_eval,eq]
    exact ih _ _

end TlsAuthentication.Foundations.Generator.Machine
