module

public import TlsAuthentication.Foundations.SignSourceLink
import all TlsAuthentication.Foundations.SignWireTrial

/-!
# Projecting a live disclosure into subsequent network rounds

The previous registers determine the old network prefix. Retain their
wiring, clipping absent bits to zero so future replies cannot change them.
Append the new payload by skipping the oracle's success bit. Only the
two earlier tape lengths are used, never this reply's contents or length.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Authority

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f next : Frame S} {pins : List Nat}

@[expose] public def extend (n front seen : Nat) (pins : List Nat) : List Nat :=
  (List.range (front+n)).map fun i =>
    if i < front then
      let address := pins[i]?.getD 0
      if address < seen+2 then address else 0
    else seen + (i-front+1) + 2

private theorem prior (live payload : Bits) (pins : List Nat) (j : Nat) :
    let p := pins[j]?.getD 0
    wire (false :: true :: (live ++ true :: payload))
      (if p < live.length+2 then p else 0) = wire (Exact.tape pins live) j := by
  have eq : wire (Exact.tape pins live) j = wire (false :: true :: live) (pins[j]?.getD 0) := by
    rw [Exact.tape,wire,List.getElem?_map]
    cases pins[j]? <;> rfl
  rw [eq]
  dsimp only
  split
  · rename_i hit
    change wire ((false :: true :: live) ++ true :: payload) _ = _
    rw [wire,List.getElem?_append_left (by simp only [List.length_cons]; omega)]
    rfl
  · rw [show wire (false :: true :: live) (pins[j]?.getD 0) = false by
      rw [wire,List.getElem?_eq_none (by simp only [List.length_cons]; omega)]
      rfl]
    rfl

public theorem extend_wire {n : Nat} (live past payload : Bits) (pins : List Nat)
    (bounded : payload.length ≤ n) (j : Nat)
    (old : j < past.length → wire (Exact.tape pins live) j = wire past j) :
    wire (Exact.tape (extend n past.length live.length pins) (live ++ true :: payload)) j =
      wire (past ++ payload) j := by
  by_cases inside : j < past.length+n
  · simp only [Exact.tape,extend,List.map_map]
    rw [wire,List.getElem?_map,List.getElem?_range inside,Option.map_some,Option.getD_some]
    simp only [Function.comp_apply]
    split
    · rename_i early
      rw [prior,old early]
      rw [wire,wire,List.getElem?_append_left early]
    · rename_i late
      change wire (live ++ true :: payload) (live.length + (j-past.length+1)) = _
      rw [wire,List.getElem?_append_right (by omega),wire,List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
      rfl
  rw [wire,List.getElem?_eq_none (by
    simp only [Exact.tape,extend,List.length_map,List.length_range]; omega),
    wire,List.getElem?_eq_none (by rw [List.length_append]; omega)]

public theorem chain (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[i]? = some r) (here : (positions d a ω x)[i]? = some f)
    (after : (positions d a ω x)[i+1]? = some next)
    (tag : control r f.past = 6)
    {front seen : Nat} (network : f.past.length = front)
    (oracle : (feed d plan a ω x i).length = seen)
    (old : ∀ j, j < front → wire (Exact.tape pins (feed d plan a ω x i)) j = wire f.past j) :
    ∀ j, wire (Exact.tape (extend (q.endpoint*q.endpoint) front seen pins)
      (feed d plan a ω x (i+1))) j = wire next.past j := by
  obtain ⟨payload,networkEq,oracleEq⟩ := align_disclosure env hw hit done round here after tag
  have size := Online.feed_length env hw hit done (i+1)
  rw [oracleEq,List.length_append,List.length_cons] at size
  subst front seen
  rw [networkEq,oracleEq]
  exact fun j => extend_wire _ _ _ _ (by omega) j (old j)

/-- A single fixed public width suffices to connect the first disclosure
to an arbitrary second round. Neither the credential nor its length needs
to be fixed across supported runs. -/
public theorem second (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[0]? = some r) (after : (positions d a ω x)[1]? = some next)
    (tag : control r (initialBits (d.publicInput ω)) = 6)
    {width : Nat} (size : (initialBits (d.publicInput ω)).length = width) (u : Round) :
    Projects u (extend (q.endpoint*q.endpoint) width width (Exact.historyPins q.endpoint []))
      (feed d plan a ω x 1) next.past := by
  have start : feed d plan a ω x 0 = initialBits (d.publicInput ω) := by
    simp only [feed,replies,List.take_zero,List.flatMap_nil,List.append_nil]
  have all := chain (pins := Exact.historyPins q.endpoint []) env hw hit done round
    (first_position env hw hit done) after tag size (start ▸ size)
    (fun j _ => by rw [start]; exact Registers.empty_agrees (Registers.input_size env.cost hw) j)
  exact ⟨fun j _ => all j,fun _ j _ => all j⟩

end TlsAuthentication.Foundations.Signatures.Order.Source
