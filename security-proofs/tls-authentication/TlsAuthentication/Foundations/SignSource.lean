module

public import TlsAuthentication.Foundations.SignSourcePlay

/-!
# Direct network projections inside the original adaptive signing reduction

At any selected position, the player uses the original network register
dependencies, a single disclosure selector and the original directory
index. Other positions may still require service and TLS computations.
The branch test and wiring are chosen before sampling. A stopped branch
only has to disable the disclosure selector at a padded position.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Authority

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {ω : Ω} {x : Observation} {r : Round} {i : Nat}

public theorem after_cut (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (none : (positions d a ω x)[i]? = Option.none) :
    atRound d plan a z ω x i = idle := by
  obtain ⟨adv,_,y,run,yes,_,last,t,b,w,cap,_⟩ := hit
  obtain rfl := Spec.Partial.done.inj (done.symm.trans run)
  have recd : Recorded d plan a z ω x w := ⟨hw,adv,done,yes,last,t,b,cap⟩
  have beyond := List.getElem?_eq_none_iff.mp none
  rw [(tracks_actual env.server hw a x).length] at beyond
  have lt := (List.getElem?_eq_some_iff.mp round).choose
  rw [atRound,policy_eq env recd,target,nextMove,calls,List.getElem?_append_right beyond,
    List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),Option.map_some,
    Option.getD_some]
  rw [(List.mem_replicate.mp (List.getElem_mem _)).2]
  rfl

@[expose] public def install (rs : Program) (use : Nat → Bool) (pins : Nat → List Nat)
    (f : Online.Schedule d.limits q) : Online.Schedule d.limits q :=
  { f with ask := fun j => if use j then ask q (rs[j]?.getD Online.blank) (pins j) else f.ask j }

@[expose] public def player (a : d.Attacker) (use : Nat → Bool) (pins : Nat → List Nat)
    (f : Online.Schedule d.limits q) : Oracle.Player :=
  (install (d := d) a.val use pins f).program (route use 0 a.val)

public theorem read_player (a : d.Attacker) (use : Nat → Bool) (pins : Nat → List Nat)
    (f : Online.Schedule d.limits q) (round : a.val[i]? = some r) :
    (player a use pins f).queries[i]? =
      some (if use i then op q r (pins i) else (f.ask i).query r) := by
  have atIndex := route_at use round
  have hi := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [List.getElem?_eq_getElem hi] at atIndex
  have val := Option.some.inj atIndex
  rw [List.getElem?_eq_getElem (by
    change i < (Online.queries _ _ (route use 0 a.val)).length
    rwa [Online.query_length])]
  simp only [player,Online.Schedule.program,Online.queries,List.getElem_map,List.getElem_zipIdx,
    Nat.zero_add,val,install,round,Option.getD_some]
  split <;> rfl

public theorem covers (env : Conditional.Environment d plan en q)
    (use : Nat → Bool) (pins : Nat → List Nat) (f : Online.Schedule d.limits q)
    (direct : ∀ ω, d.law.support ω → Cell d plan (instrument Recorder.actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      ∀ i r, a.val[i]? = some r → use i = true →
      match (positions d a ω x)[i]? with
      | some frame => control r frame.past ≠ 5 ∧
          Projects r (pins i) (feed d plan a ω x i) frame.past
      | none => control r (Exact.tape (pins i) (feed d plan a ω x i)) < 6)
    (other : ∀ ω, d.law.support ω → Cell d plan (instrument Recorder.actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      ∀ i r, a.val[i]? = some r → use i = false →
        Same (d.publicInput ω) (Oracle.eval ((f.ask i).query r) (feed d plan a ω x i))
          (atRound d plan a z ω x i))
    (last : ∀ ω, d.law.support ω → Cell d plan (instrument Recorder.actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      let m := Oracle.eval ⟨f.left.result,f.right.result⟩ (feed d plan a ω x a.val.length)
      let n := atRound d plan a z ω x a.val.length
      m.tag = n.tag ∧ keyAt (d.publicInput ω) m.index = keyAt (d.publicInput ω) n.index ∧
        m.left = n.left ∧ m.right = n.right) :
    Covers d plan en q (instrument Recorder.actual) a z := by
  have depth : (player a use pins f).queries.length = a.val.length :=
    (Online.query_length _ _ _).trans (route_length use 0 a.val)
  refine play env (player a use pins f)
    (eligible env.cost a use (install (d := d) a.val use pins f)) depth ?_ last
  intro w hw hit obs done j c found
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [depth] at lt
  have round := List.getElem?_eq_getElem lt
  rw [read_player _ _ _ _ round] at found
  obtain rfl := Option.some.inj found
  cases yes : use j with
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true)]
    exact other w hw hit obs done j _ round yes
  | true =>
    rw [ite_eq_left rfl]
    have current := direct w hw hit obs done j _ round yes
    cases atPos : (positions d a w obs)[j]? with
    | some frame =>
      rw [atPos] at current
      exact (nonserver env hw hit done round atPos current.1 current.2).1
    | none =>
      rw [atPos] at current
      dsimp only at current
      rw [after_cut env hw hit done round atPos]
      have selectTag := (op_read q a.val[j] (pins j) _
        (Online.feed_length env hw hit done j)).1 (by omega)
      rw [ite_eq_right (by omega)] at selectTag
      exact Same.idle selectTag

end TlsAuthentication.Foundations.Signatures.Order.Source
