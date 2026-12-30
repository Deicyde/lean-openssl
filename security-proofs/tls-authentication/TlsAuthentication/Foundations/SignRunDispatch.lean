module

public import TlsAuthentication.Foundations.SignRunCursor
public import TlsAuthentication.Foundations.SignSource
import all TlsAuthentication.Foundations.SignSourceAlias
import all TlsAuthentication.Foundations.SignSourceActual
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignOnlineQuery
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all Spec

/-!
# A single signing-game query for each network instruction

A missing frame pads the player with an idle move. Otherwise the current
public network tape determines the control value, any selected directory
index and service packet, and the ordered service request history.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Composition Experiment Spec.TlsConn Source Online

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {ω : Ω} {x : Observation}
  {i : Nat} {f : Frame S} {r : Round} {plan : ServicePlan S}
  {q : Resources} {en : Enrollment Ω} {z : Advice d}


@[expose] public def dispatch (plan : ServicePlan S) (p : PublicInput) (tape : Bytes)
    (program : Program) (i : Nat) (r : Round) : Option Bits → Oracle.Move
  | none => idle
  | some past =>
    if control r past = 5 then askAt plan p tape program i r past
    else if control r past = 6 then ⟨6,index r past,[],[]⟩
    else idle

public theorem dispatch_needed (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x)
    (round : a.val[i]? = some r) :
    Same (d.publicInput u.val)
      (dispatch plan (d.publicInput u.val) z.1 a.val i r
        ((positions d a u.val x)[i]?.map Frame.past)) (needed i u) := by
  cases pos : (positions d a u.val x)[i]? with
  | none =>
    rw [needed,live,Synthesis.tape_eq _ u.property.2 done]
    change Same _ idle (atRound d plan a z u.val x i)
    rw [Source.after_cut env u.property.1 u.property.2 done round pos]
    exact Same.refl _ _
  | some f =>
    by_cases tag : control r f.past = 5
    · simp only [Option.map_some,dispatch,tag,↓reduceIte]
      exact server_needed env u done round pos tag
    obtain ⟨reply,step,_,_⟩ := Source.actual env u.property.1 u.property.2 done round pos
    rw [needed,live,Synthesis.tape_eq _ u.property.2 done]
    change Same _ (dispatch _ _ _ _ _ _ (some f.past)) (atRound d plan a z u.val x i)
    generalize eq : atRound d plan a z u.val x i = m at step ⊢
    cases step with
    | client small =>
      simp only [dispatch,tag,show control r f.past ≠ 6 by omega,↓reduceIte]
      exact Same.refl _ _
    | reveal g t found =>
      simp only [dispatch,t,↓reduceIte]
      exact Source.disclose_same (secret := d.server.credential (d.initial u.val) g.key) found rfl rfl
    | server t => contradiction

@[expose] public def clipped (q : Resources) (m : Oracle.Move) : Oracle.Move :=
  ⟨m.tag,min m.index q.endpoint,m.left.take 146,[]⟩

public theorem clipped_same {p : PublicInput} {m n : Oracle.Move}
    (dir : p.directory.length ≤ q.endpoint) (same : Same p m n) (shape : Compact q n) :
    Compact q (clipped q m) ∧ Same p (clipped q m) n := by
  constructor
  · refine ⟨same.1.symm ▸ shape.1,Nat.min_le_right _ _,?_,rfl⟩
    exact List.length_take_le _ _
  refine ⟨same.1,?_⟩
  rcases same.2 with done | ⟨keys,msg⟩
  · exact .inl done
  refine .inr ⟨?_,?_⟩
  · change keyAt p (min m.index q.endpoint) = _
    by_cases small : m.index ≤ q.endpoint
    · rwa [Nat.min_eq_left small]
    rw [Nat.min_eq_right (by omega),← keys,keyAt,keyAt,
      List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  · rcases msg with tag | left
    · exact .inl tag
    right
    change m.left.take 146 = n.left
    rw [left]
    exact List.take_of_length_le shape.2.2.1

public theorem bounded_dispatch (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x)
    (round : a.val[i]? = some r) :
    let move := clipped q (dispatch plan (d.publicInput u.val) z.1 a.val i r
      ((positions d a u.val x)[i]?.map Frame.past))
    Compact q move ∧ Same (d.publicInput u.val) move (needed i u) :=
  clipped_same (directory_length env.cost u.property.1) (dispatch_needed env u done round)
    (question_size env (List.getElem?_eq_some_iff.mp round).choose u)

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
