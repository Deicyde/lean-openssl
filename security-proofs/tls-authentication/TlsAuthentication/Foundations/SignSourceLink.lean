module

public import TlsAuthentication.Foundations.SignSource
import all TlsAuthentication.Foundations.SignSourcePrefix

/-!
# Aligning a disclosure response with the next network frame

Network continuations receive the byte string, while the oracle appends
an extra success flag. Both encodings come from the same retained
credential, even if the handle is an alias and other queries came first.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f next : Frame S} {pins : List Nat}

private theorem adjacent {g : Game Ω S A} {s₀ : S} {p : PublicInput}
    (honest : HonestServer g plan) (sc : Script) (s : S) (past : Bits)
    (log : List (Call × Result)) (rs : Program) (runEq : run p rs past = sc)
    (cred : g.server.credential s = g.server.credential s₀)
    (round : rs[i]? = some r) (here : (frames g.server sc s log past)[i]? = some f)
    (after : (frames g.server sc s log past)[i+1]? = some next)
    (tag : control r f.past = 6) :
    ∃ entry, p.directory[index r f.past]? = some entry ∧
      next.past = f.past ++ octets ((g.server.credential s₀ entry.key).getD []) := by
  induction sc generalizing s past log rs i with
  | stop => simp [frames] at here
  | client cmd cont ih =>
    cases rs with
    | nil => simp at round
    | cons u rs =>
      obtain ⟨low,more⟩ := client_run runEq
      cases log with
      | nil => simp [frames] at here
      | cons entry tail =>
        obtain ⟨call,result⟩ := entry
        rw [frames] at here after
        split at here
        · rename_i ended
          rw [ite_eq_left ended] at after
          simp at after
        · rename_i active
          rw [ite_eq_right active] at after
          cases i with
          | zero =>
            cases here
            cases round
            change control _ past = 6 at tag
            omega
          | succ j => exact ih result s _ tail rs (more result) cred round here after
  | server id bs cont ih =>
    cases rs with
    | nil => simp at round
    | cons u rs =>
      obtain ⟨t,_,_,more⟩ := server_run runEq
      obtain ⟨mid,reply,entries,h⟩ : ∃ mid reply entries,
          g.server.receive s id bs = (mid,reply,entries) := ⟨_,_,_,rfl⟩
      have keep : g.server.credential mid = g.server.credential s₀ := by
        have step := honest.transition _ _ _ _ _ _ h
        unfold ServicePlan.Step at step
        split at step
        · exact step.2.1.trans cred
        rw [step.1,cred]
      rw [frames,h] at here after
      cases i with
      | zero =>
        cases here
        cases round
        exact (show False from by rw [show control _ past = 6 from tag] at t; contradiction).elim
      | succ j => exact ih reply mid _ log rs (more reply) keep round here after
  | corrupt k cont ih =>
    cases rs with
    | nil => simp at round
    | cons u rs =>
      obtain ⟨_,⟨entry,found,rfl⟩,more⟩ := corrupt_run runEq
      rw [frames] at here after
      cases i with
      | zero =>
        cases here
        cases round
        rw [List.getElem?_cons_succ] at after
        have pos := (List.getElem?_eq_some_iff.mp after).choose
        have frame := Option.some.inj (after.symm.trans
          (first_frame g.server _ _ _ _ pos))
        exact ⟨entry,found,by rw [frame,cred]⟩
      | succ j => exact ih _ s _ log rs (more _) cred round here after

public theorem align_disclosure (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (here : (positions d a ω x)[i]? = some f)
    (after : (positions d a ω x)[i+1]? = some next)
    (tag : control r f.past = 6) :
    ∃ payload : Bits, next.past = f.past ++ payload ∧
      feed d plan a ω x (i+1) = feed d plan a ω x i ++ (true :: payload) := by
  obtain ⟨entry,found,eq⟩ := adjacent env.server (d.game.script a ω) (d.initial ω)
    (initialBits (d.publicInput ω)) x.log a.val rfl rfl round here after tag
  obtain ⟨reply,step,more,_⟩ := actual env hw hit done round here
  generalize act : atRound d plan a z ω x i = n at step
  cases step with
  | client low => omega
  | server t => omega
  | reveal g _ lookup =>
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    obtain ⟨sk,cred,_⟩ := env.registry.ownership ω hw entry (List.mem_of_getElem? found)
    change next.past = f.past ++ octets ((d.server.credential (d.initial ω) entry.key).getD []) at eq
    rw [cred] at more eq
    exact ⟨octets sk,eq,more⟩

end TlsAuthentication.Foundations.Signatures.Order.Source
