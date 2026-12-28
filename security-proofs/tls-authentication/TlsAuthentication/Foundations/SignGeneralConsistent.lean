module

public import TlsAuthentication.Foundations.SignGeneralVisible
public import TlsAuthentication.Foundations.ReplayClient
import all TlsAuthentication.Foundations.ReplayLog
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Causality of adaptive requests

A common request is produced before the next answer is compared.
A differing answer frees every subsequent request. When all answers
agree, the entire recorded TLS trace agrees too.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Targets.Recorder Composition Experiment Spec.TlsConn

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {s u : S}
  {addr : Vector UInt8 4} {a b : Spec.Host} {l : Limits}
  {st last other : Spec.TlsConn.State} {i : Nat} {xs ys : List (Call × Result)} {t z : Trace}
  {world world' : World} {pending pending' : History} {prior prior' : List ServerSend}


public inductive Consistent (P : Prop) : List Row → List Row → Prop where
  | nil (done : P) : Consistent P [] []
  | cons {x y : Row} {xs ys : List Row}
      (same : x.1 = y.1) (more : x.2 = y.2 → Consistent P xs ys) :
      Consistent P (x :: xs) (y :: ys)

public theorem Consistent.map {P Q : Prop} {rs ts : List Row}
    (h : Consistent P rs ts) (f : P → Q) : Consistent Q rs ts := by
  induction h with
  | nil done => exact .nil (f done)
  | cons same _ ih => exact .cons same ih

public theorem rows_consistent (honest : HonestServer g plan) (script : Script)
    (time : ∀ k, a k .clock 0 / 10^9 = b k .clock 0 / 10^9)
    (grid : ∀ k, k < l.rounds + 1 → ∀ j, j < l.bytesPerPart →
      a k .randomByte j = b k .randomByte j)
    (rel : Visible g.server plan s u)
    (x : Branch ((compile g.server script s pending).plan prior) xs world)
    (y : Branch ((compile g.server script u pending').plan prior') ys world')
    (limit : stepBudget (spec addr) a l ((compile g.server script s pending).plan prior) i st)
    (prev : Possible Total (core st)) (live : last.stage ≠ .failed)
    (first : Logged (instrument actual) addr a i st xs last t)
    (second : Logged (instrument actual) addr b i st ys other z) :
    Consistent (t = z) (rows g.server plan script s xs) (rows g.server plan script u ys) := by
  induction script generalizing s u pending pending' prior prior' i st xs ys t z with
  | stop =>
    rw [compile,Schedule.plan] at x y
    cases x
    cases y
    cases first
    cases second
    exact .nil rfl
  | corrupt key next ih =>
    rw [compile] at x y limit
    rw [rows,rows]
    refine .cons (by rw [rel.profile]; rfl) ?_
    intro answers
    have same := disclose_eq (p := plan.profile s) (p' := plan.profile u) (k := key)
      (x := g.server.credential s key) (y := g.server.credential u key) answers
    rw [same] at x limit ⊢
    exact ih _ rel x y limit prev first second
  | server id packet next ih =>
    obtain ⟨s',reply,entries,left⟩ :
        ∃ m r e, g.server.receive s id packet = (m,r,e) := ⟨_,_,_,rfl⟩
    obtain ⟨u',reply',entries',right⟩ :
        ∃ m r e, g.server.receive u id packet = (m,r,e) := ⟨_,_,_,rfl⟩
    rw [compile,left] at x limit
    rw [compile,right] at y
    rw [rows,rows,left,right]
    dsimp only
    refine .cons rel.question_eq ?_
    intro answers
    obtain ⟨rfl,post⟩ := rel.step (honest.transition _ _ _ _ _ _ left)
      (honest.transition _ _ _ _ _ _ right) answers
    exact ih _ post x y limit prev first second
  | client cmd next ih =>
    have cmds := Bridge.schedule_calls x
    rw [compile,Schedule.plan] at x y limit
    cases x with
    | @ask _ cont r tail _ path =>
      cases y with
      | ask path' =>
        cases first with
        | @cons _ _ _ _ mid chunk _ _ rest original traced _ _ _ _ more =>
          cases second with
          | cons _ traced' _ _ _ _ more' =>
            have midLive := plays_alive (logged_plays more)
              (fun q m => cmds q (List.mem_cons_of_mem _ m)) live
            let n := ((spec addr).step st cmd.call).run.runFrom (a (i+1)) (fun _ => 0)
            have eq : ((spec addr).step st cmd.call).run.runFrom (a (i+1)) (fun _ => 0) =
                (.done (mid,r),n.2) := Prod.ext original rfl
            erw [stepBudget.eq_def] at limit
            dsimp only at limit
            erw [eq] at limit
            obtain ⟨calls,bytes,remaining⟩ := limit
            have stamp := equal_stamp (a := a) (b := b) (i := i) (q := cmd)
              prev midLive original (time _) (fun j lt => grid _ (Nat.succ_lt_succ calls) _
                (Nat.lt_of_lt_of_le lt bytes))
            rw [traced,traced'] at stamp
            cases stamp
            rw [rows,rows]
            by_cases cut : (cmd.call,r) = (Call.connect,Result.ret 1)
            · rw [ite_eq_left (Or.inr cut),ite_eq_left (Or.inr cut)]
              dsimp only at path path'
              rw [ite_eq_left cut] at path path'
              cases path
              cases path'
              cases more
              cases more'
              exact .cons rfl (fun _ => .nil rfl)
            · have pass : ¬ (cmd.call ≠ cmd.call ∨ (cmd.call,r) = (Call.connect,Result.ret 1)) :=
                fun e => cut (e.resolve_left (fun ne => ne rfl))
              rw [ite_eq_right pass,ite_eq_right pass]
              obtain ⟨cfg,past,raw,out,before⟩ := prev
              obtain ⟨_,_,_,_,_,_,_,_,_,_,post⟩ := advance (actual_advances addr cfg) cmd
                (s := st) (host := a) (i := i) before original midLive
              dsimp only at path path' remaining
              rw [ite_eq_right cut] at path path' remaining
              exact .cons rfl (fun _ => (ih _ rel path path' remaining ⟨cfg,_,_,_,post⟩ more more').map
                (fun same => congrArg (chunk ++ ·) same))

end TlsAuthentication.Foundations.Signatures.Order
