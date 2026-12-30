module

public import TlsAuthentication.Foundations.SignSourceCone

/-!
# The actual disclosure instruction and signing reply at any reached round

All positions are from the pinned network script and the accepting client
run. Each game reply is the chronological suffix of the next live tape.
The selected index need never be compared with the canonical handle.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f : Frame S} {pins : List Nat}

private theorem suffix {xs : List Row} {row : Row} (h : xs[i]? = some row) :
    replies xs (i+1) = replies xs i ++ row.2 := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      cases h
      simp [replies]
    | succ i =>
      have tail := ih (i := i) h
      simp only [replies,List.take_succ_cons,List.flatMap_cons,List.append_assoc] at tail ⊢
      rw [tail]

private theorem in_order {xs : List Row} {row : Row} {srv : Server S} {s : S}
    {p : PublicInput} {h : History} {coins : Nat → Bytes} {slots start : Nat}
    (valid : ValidRows srv s p h coins slots start xs) (hit : xs[i]? = some row) :
    ∃ j k, Answer srv s p h coins slots j row.1 k row.2 := by
  induction valid generalizing i with
  | nil => simp at hit
  | cons ans _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,_,ans⟩
    | succ i => exact ih hit

@[expose] public noncomputable def atRound (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (z : Advice d) (ω : Ω) (x : Observation) (i : Nat) : Oracle.Move :=
  policy d plan a z i (wire (feed d plan a ω x i))

public theorem actual (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (position : (positions d a ω x)[i]? = some f) :
    let m := atRound d plan a z ω x i
    ∃ reply, Step d.server plan (d.publicInput ω) (d.initial ω) r f (m,reply) ∧
      feed d plan a ω x (i+1) = feed d plan a ω x i ++ reply ∧
      ∃ j k, Answer d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
        (fun j => (ordered d plan en a z ω)[j]?.getD []) plan.slots j m k reply := by
  obtain ⟨fixed,_,y,run,yes,_,last,t,b,w,cap,_⟩ := hit
  obtain rfl := Spec.Partial.done.inj (done.symm.trans run)
  have recd : Recorded d plan a z ω x w := ⟨hw,fixed,done,yes,last,t,b,cap⟩
  obtain ⟨⟨m,reply⟩,found,step⟩ := (tracks_actual env.server hw a x).read round position
  have len := (List.getElem?_eq_some_iff.mp found).choose
  have call : (calls d plan a ω x)[i]? = some (m,reply) := by
    rw [calls,List.getElem?_append_left len,found]
  have valid := actual_valid env hw fixed done yes
  have ans := in_order valid found
  have same : atRound d plan a z ω x i = m := by
    rw [atRound,policy_eq env recd,target,nextMove,call]
    rfl
  dsimp only
  rw [same]
  refine ⟨reply,step,?_,ans⟩
  rw [feed,feed,suffix call,List.append_assoc]

public theorem disclosure (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (position : (positions d a ω x)[i]? = some f)
    (tag : control r f.past = 6)
    (inputs : Projects r pins (feed d plan a ω x i) f.past) :
    let bits := feed d plan a ω x i
    let m := Oracle.eval (op q r pins) bits
    let p := d.publicInput ω
    let coins := fun j => (ordered d plan en a z ω)[j]?.getD []
    m.tag = 6 ∧ m.index = index r f.past ∧
    Same p m (atRound d plan a z ω x i) ∧
    ∃ g sk, p.directory[m.index]? = some g ∧ d.server.credential (d.initial ω) g.key = some sk ∧
      feed d plan a ω x (i+1) = bits ++ (true :: octets sk) ∧
      ∀ st, query d.server (d.initial ω) p coins plan.slots st m =
        ({st with revealed := g.key :: st.revealed},true :: octets sk) := by
  obtain ⟨reply,step,next,_⟩ := actual env hw hit done round position
  obtain ⟨ctrl,idx⟩ := projected (Online.feed_length env hw hit done i) inputs
  rw [tag] at ctrl
  have mt := ctrl (by decide)
  rw [ite_eq_left rfl] at mt
  generalize act : atRound d plan a z ω x i = n at step ⊢
  cases step with
  | client small => omega
  | server t => omega
  | reveal g _ found =>
    have price := directory_length env.cost hw
    have below := (List.getElem?_eq_some_iff.mp found).choose
    have mi := idx tag (by omega)
    obtain ⟨sk,cred,_⟩ := env.registry.ownership ω hw g (List.mem_of_getElem? found)
    refine ⟨mt,mi,disclose_same (secret := d.server.credential (d.initial ω) g.key) found mt mi,
      g,sk,by rw [mi]; exact found,cred,?_,?_⟩
    · simp only [cred] at next
      exact next
    intro st
    simp [query,mi,found,cred,mt]

/-- All reached non-service rounds use the same instruction shape. The
proof transfers the full signing-game Answer including the read counter. -/
public theorem nonserver (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (position : (positions d a ω x)[i]? = some f)
    (notServer : control r f.past ≠ 5)
    (inputs : Projects r pins (feed d plan a ω x i) f.past) :
    let bits := feed d plan a ω x i
    let m := Oracle.eval (op q r pins) bits
    Same (d.publicInput ω) m (atRound d plan a z ω x i) ∧
      ∃ reply j k, feed d plan a ω x (i+1) = bits ++ reply ∧
        Answer d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
          (fun j => (ordered d plan en a z ω)[j]?.getD []) plan.slots j m k reply := by
  obtain ⟨reply,step,next,j,k,ans⟩ := actual env hw hit done round position
  have same : Same (d.publicInput ω) (Oracle.eval (op q r pins) (feed d plan a ω x i))
      (atRound d plan a z ω x i) := by
    by_cases yes : control r f.past = 6
    · exact (disclosure env hw hit done round position yes inputs).2.2.1
    have tag := (projected (Online.feed_length env hw hit done i) inputs).1
    generalize act : atRound d plan a z ω x i = n at step ⊢
    cases step with
    | server t => contradiction
    | reveal => contradiction
    | client small =>
      rw [ite_eq_right yes] at tag
      exact Same.idle (tag (by omega))
  exact ⟨same,reply,j,k,next,same.answer ans⟩

end TlsAuthentication.Foundations.Signatures.Order.Source
