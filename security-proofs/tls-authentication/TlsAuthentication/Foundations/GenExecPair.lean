module

public import TlsAuthentication.Foundations.GenExecHello
public import TlsAuthentication.Foundations.GenExecRows
import all TlsAuthentication.Foundations.DrawChain
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.DrawPath
import all TlsAuthentication.Targets.Client
import all tls.ClientComp

/-! # The two exact draw blocks of a fresh retry

Both blocks are taken from the actual recorded trace. The same draw
meter pays for the concatenation even if the program continues with
certificate and signature checks.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
variable {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
  {ys : List Reply} {cfg : Config} {c : Oracle.Instruction} {ε : Rat} {P : Ω → Prop}

private theorem row_eq (t : Trace) : receipts 1 t = offerRow 1 (replies t) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | incoming => exact ih
    | action op reply =>
      cases op <;> try exact ih
      exact congrArg (List.cons _) ih

public theorem blocks_fit (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (within : ¬ Meter.Overrun d q.draws a u)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) view last t b w)
    (pref : xs ++ ys <+: replies t) :
    volume (offerRow 1 xs ++ offerRow 2 ys) ≤ q.draws := by
  obtain ⟨_,_,_,_,_,_,_,price,fee,_⟩ := Recorder.captured_draws env hu within done cap
  obtain ⟨tail,eq⟩ := pref
  have charge := charge_eq 1 t
  rw [row_eq,← eq] at charge
  simp only [offerRow,volume,List.map_append,List.sum_append,List.map_map,Function.comp_def] at charge ⊢
  unfold volume at price fee
  omega

public theorem fresh_block (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) view last t b w)
    (pref : xs.map event <+: t)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (fresh : NewShare (d.publicInput u).cfg b t) :
    ∃ ys, xs ++ ys <+: replies t ∧ ys.map Prod.fst = retrySchedule (d.publicInput u).cfg := by
  obtain ⟨rs,front,_,more⟩ := captured_hello_replies cap
  obtain ⟨tail,cut⟩ := pref
  have left : xs <+: replies t :=
    ⟨replies tail,by rw [← cut,replies_append,replies_event]⟩
  have eq : rs.map Prod.fst = xs.map Prod.fst ++ retrySchedule (d.publicInput u).cfg := by
    rw [demand]
    exact more fresh
  have le := congrArg List.length eq
  simp only [List.length_map,List.length_append] at le
  have small : xs <+: rs := by
    obtain ⟨ys,hys⟩ := left
    obtain ⟨zs,hzs⟩ := front
    have e := congrArg (List.take xs.length) (hys.trans hzs.symm)
    rw [List.take_left,List.take_append_of_le_length (by omega)] at e
    rw [e]
    exact List.take_prefix _ _
  obtain ⟨ys,rfl⟩ := small
  rw [List.map_append] at eq
  exact ⟨ys,front,List.append_cancel_left eq⟩

end TlsAuthentication.Foundations.Generator.Machine
