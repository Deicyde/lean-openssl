module

public import TlsAuthentication.Foundations.SignPassive

/-!
# Gate-free transitions for static reply bits

A passive query contributes only a false bit to the live oracle tape.
All formerly valid projections survive, including out-of-range zero
reads. New pins can insert known response bits. A write after a connect
only needs its effective byte count, never any byte values.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Source Authority

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f next : Frame S} {width : Nat} {pins : List Nat}

/-- Preserve the old positions and supply the new response by constant
wires. An address beyond the former layout maps to the false register. -/
@[expose] public def insert (front : Nat) (pins : List Nat) (answer : Bits) :=
  (List.range front).map (fun j => pins[j]?.getD 0) ++
    answer.map (fun b => if b then 1 else 0)

private theorem append_false (xs : Bits) (i : Nat) : wire (xs ++ [false]) i = wire xs i := by
  by_cases h : i < xs.length
  · rw [wire,wire,List.getElem?_append_left h]
  rw [wire,wire,List.getElem?_eq_none (Nat.le_of_not_lt h),List.getElem?_append_right (by omega)]
  cases i-xs.length <;> rfl

public theorem insert_ok (live past answer : Bits) (pins : List Nat)
    (old : ∀ j, j < past.length → wire (Exact.tape pins live) j = wire past j) :
    Exact.tape (insert past.length pins answer) (live ++ [false]) = past ++ answer := by
  simp only [Exact.tape,insert,List.map_append,List.map_map]
  congr 1
  · apply List.ext_getElem (by simp)
    intro j _ hj
    rw [List.getElem_map,List.getElem_range,Function.comp_apply]
    change wire ((false :: true :: live) ++ [false]) _ = _
    rw [append_false,← show wire past j = past[j] from by rw [wire,List.getElem?_eq_getElem hj]; rfl,
      ← old j hj,Exact.tape,wire,wire,List.getElem?_map]
    cases pins[j]? <;> rfl
  · apply List.ext_getElem (by simp)
    intro j _ _
    rw [List.getElem_map,Function.comp_apply]
    cases answer[j] <;> rfl

public theorem transition (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (here : (positions d a ω x)[i]? = some f)
    (after : (positions d a ω x)[i+1]? = some next) (client : control r f.past < 5)
    (ready : known (Before a.val (positions d a ω x) i) (request r f.past).call)
    (old : ∀ j, j < f.past.length →
      wire (Exact.tape pins (feed d plan a ω x i)) j = wire f.past j) :
    Exact.tape (insert f.past.length pins (response r f.past))
      (feed d plan a ω x (i+1)) = next.past := by
  obtain ⟨later,_,more⟩ := step env hw hit done round here after client ready
  rw [later,more]
  exact insert_ok _ _ _ _ old

public theorem feed_transition (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (here : (positions d a ω x)[i]? = some f)
    (after : (positions d a ω x)[i+1]? = some next) (write : control r f.past = 2)
    (front : f.past.length = width) {n : Nat}
    (count : min (readNat (gates f.past r.code) r.count) r.packet.length = n)
    (old : ∀ j, j < width → wire (Exact.tape pins (feed d plan a ω x i)) j = wire f.past j) :
    Exact.tape (insert width pins (clientReply (.ret n))) (feed d plan a ω x (i+1)) =
      next.past := by
  have ok : known (Before a.val (positions d a ω x) i) (request r f.past).call := by
    simp [request,write,known,Command.call,universal]
  have eq := transition env hw hit done round here after (by omega) ok
    (pins := pins) (fun j lt => old j (by omega))
  simp only [front,response,request,write,Command.call,beforeResult,packet,Oracle.payload,
    List.length_map,List.length_take,count] at eq
  exact eq

public theorem fixed_projection (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (pos : (positions d a ω x)[i]? = some f) (round : a.val[i]? = some r)
    (before : Prefix a.val (positions d a ω x) i)
    (size : (initialBits (d.publicInput ω)).length = width) {answers : Bits}
    (bits : compute (a.val.take i) (initialBits (d.publicInput ω)) =
      initialBits (d.publicInput ω) ++ answers) :
    Projects r (Exact.historyPins width answers) (feed d plan a ω x i) f.past := by
  obtain ⟨history,padded⟩ := prior env hw hit done pos round before
  rw [history,bits,padded,← size]
  unfold Projects Inputs
  rw [Exact.history_read]
  exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

end TlsAuthentication.Foundations.Signatures.Order.Passive
