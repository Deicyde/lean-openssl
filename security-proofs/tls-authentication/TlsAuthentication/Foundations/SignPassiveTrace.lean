module

public import TlsAuthentication.Foundations.SignPassiveReplies
import all TlsAuthentication.Foundations.SignSourcePrefix

/-! # Exact passive replies at arbitrary visited network positions -/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Targets.Recorder Composition Experiment Spec.TlsConn Circuit Source

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f next : Frame S} {p : PublicInput}

@[expose] public def request (r : Round) (past : Bits) : Command :=
  let n := index r past
  match control r past with
  | 2 => .feed (packet r past)
  | 3 => .drain n
  | 4 => .getError (if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2))
  | _ => .connect

@[expose] public def response (r : Round) (past : Bits) : Bits :=
  clientReply (beforeResult (request r past).call)

@[expose] public def Before (rs : Program) (fs : List (Frame S)) (i : Nat) : Prop :=
  ∀ j, j < i → ∀ u g, rs[j]? = some u → fs[j]? = some g → control u g.past ≠ 1

private theorem tail {rs : Program} {fs : List (Frame S)} {u : Round} {g : Frame S}
    (h : Before (u :: rs) (g :: fs) (i+1)) : Before rs fs i :=
  fun j lt v b cur atB => h (j+1) (Nat.succ_lt_succ lt) v b cur atB

private theorem decode {rs : Program} {past : Bits} {cmd : Command} {cont : Result → Script}
    (h : run p (r :: rs) past = .client cmd cont) :
    request r past = cmd ∧ (control r past ≠ 1 → cmd.call ≠ .connect) := by
  rw [run] at h
  dsimp only at h
  unfold request Source.control
  split at h
  all_goals first
    | contradiction
    | cases h; rename_i tag; rw [tag]; exact ⟨rfl,by simp [Command.call]⟩
    | split at h <;> contradiction

private theorem adjacent (srv : Server S) (sc : Script) (s : S) (past : Bits)
    (log : List (Call × Result)) (rs : Program) (runEq : run p rs past = sc)
    {fresh : Prop} (answers : Correct fresh log)
    (round : rs[i]? = some r) (here : (frames srv sc s log past)[i]? = some f)
    (after : (frames srv sc s log past)[i+1]? = some next)
    (client : control r f.past < 5)
    (ready : known (fresh ∧ Before rs (frames srv sc s log past) i) (request r f.past).call) :
    next.past = f.past ++ response r f.past := by
  induction sc generalizing s past log rs i fresh with
  | stop => simp [frames] at here
  | client cmd cont ih =>
    cases rs with
    | nil => simp at round
    | cons u rs =>
      have ⟨eq,no⟩ := decode runEq
      have more := (client_run runEq).2
      cases log with
      | nil => simp [frames] at here
      | cons entry rest =>
        obtain ⟨call,result⟩ := entry
        rw [frames] at here after ready
        split at here
        · rename_i ended
          rw [ite_eq_left ended] at after
          simp at after
        · rename_i go
          rw [ite_eq_right go] at after ready
          have same := Classical.byContradiction (not_or.mp go).1
          subst call
          rw [Correct] at answers
          cases i with
          | zero =>
            cases here
            cases round
            rw [List.getElem?_cons_succ] at after
            have pos := (List.getElem?_eq_some_iff.mp after).choose
            have head := Option.some.inj (after.symm.trans
              (Source.first_frame srv _ _ _ _ pos))
            dsimp only at ready ⊢
            rw [eq] at ready
            have ok := answers.1 ⟨ready.1,ready.2.imp And.left id⟩
            rw [head,response,eq,ok]
          | succ j =>
            refine ih result s _ rest rs (more result) answers.2 round here after ?_
            refine ⟨ready.1,ready.2.imp ?_ id⟩
            rintro ⟨before,clean⟩
            exact ⟨⟨before,no (clean 0 (by omega) u ⟨past,s⟩ rfl rfl)⟩,tail clean⟩
  | server id bs cont ih =>
    cases rs with
    | nil => simp at round
    | cons u rs =>
      obtain ⟨t,_,_,more⟩ := server_run runEq
      rw [frames] at here after ready
      dsimp only at here after ready
      cases i with
      | zero =>
        cases here
        cases round
        dsimp only at client
        omega
      | succ j =>
        exact ih _ _ _ log rs (more _) answers round here after
          ⟨ready.1,ready.2.imp (fun h => ⟨h.1,tail h.2⟩) _root_.id⟩
  | corrupt k cont ih =>
    cases rs with
    | nil => simp at round
    | cons u rs =>
      obtain ⟨t,_,more⟩ := corrupt_run runEq
      rw [frames] at here after ready
      cases i with
      | zero =>
        cases here
        cases round
        dsimp only at client
        omega
      | succ j =>
        exact ih _ s _ log rs (more _) answers round here after
          ⟨ready.1,ready.2.imp (fun h => ⟨h.1,tail h.2⟩) id⟩

public theorem step (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (here : (positions d a ω x)[i]? = some f)
    (after : (positions d a ω x)[i+1]? = some next) (client : control r f.past < 5)
    (ready : known (Before a.val (positions d a ω x) i) (request r f.past).call) :
    next.past = f.past ++ response r f.past ∧
    atRound d plan a z ω x i = idle ∧
    feed d plan a ω x (i+1) = feed d plan a ω x i ++ [false] := by
  obtain ⟨reply,dispatch,more,_⟩ := Source.actual env hw hit done round here
  obtain ⟨_,_,view,run,_,_,last,t,b,w,cap,_⟩ := hit
  obtain rfl := Spec.Partial.done.inj (done.symm.trans run)
  refine ⟨adjacent d.server (d.game.script a ω) (d.initial ω)
    (initialBits (d.publicInput ω)) x.log a.val rfl (correct done cap) round here after client
    ⟨ready.1,ready.2.imp (fun yes => ⟨True.intro,yes⟩) id⟩,?_⟩
  generalize act : atRound d plan a z ω x i = m at dispatch ⊢
  cases dispatch with
  | client => exact ⟨rfl,more⟩
  | server => omega
  | reveal => omega

end TlsAuthentication.Foundations.Signatures.Order.Passive
