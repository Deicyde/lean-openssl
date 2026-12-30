module

public import TlsAuthentication.Foundations.SignSourceActual
import all TlsAuthentication.Foundations.SignOnlineLast
import all TlsAuthentication.Foundations.SignWireTrial

/-!
# Unconditional initial dispatch and public-prefix projections

The same fixed wiring works on every supported sample at the initial
round. It continues to work at any later position whose actual register
dependencies lie in the public prefix, independently of all prior replies.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Authority

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f : Frame S}

private theorem first_frame (srv : Server S) (sc : Script) (s : S)
    (log : List (Call × Result)) (past : Bits) (active : 0 < (frames srv sc s log past).length) :
    (frames srv sc s log past)[0]? = some ⟨past,s⟩ := by
  cases sc with
  | stop => simp [frames] at active
  | client cmd next =>
    cases log with
    | nil => simp [frames] at active
    | cons pair more =>
      obtain ⟨call,result⟩ := pair
      rw [frames]
      split <;> rfl
  | corrupt => rfl
  | server => rfl

public theorem first_position (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x) :
    (positions d a ω x)[0]? = some ⟨initialBits (d.publicInput ω),d.initial ω⟩ := by
  obtain ⟨_,_,y,run,yes,_⟩ := hit
  obtain rfl := Spec.Partial.done.inj (done.symm.trans run)
  obtain ⟨front,eq⟩ := Online.stop_client d.server plan (d.game.script a ω) (d.initial ω)
    [] [] (execute_iff.mp done).1 yes
  change actualRows d plan a ω x = front ++ [skip] at eq
  have pos : 0 < (positions d a ω x).length := by
    rw [(tracks_actual env.server hw a x).length,eq,List.length_append,List.length_singleton]
    omega
  exact first_frame _ _ _ _ _ pos

public theorem first_projection (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (a : d.Attacker) (x : Observation) (r : Round) :
    Projects r (Exact.historyPins q.endpoint []) (feed d plan a ω x 0)
      (initialBits (d.publicInput ω)) := by
  simp only [feed,replies,List.take_zero,List.flatMap_nil,List.append_nil]
  exact identity_projection r (Registers.input_size env.cost hw)

/-- The raw index is used regardless of how many aliases name the key.
No assumption on the number, length or contents of the public entries. -/
public theorem first_disclosure (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (round : a.val[0]? = some r) (tag : control r (initialBits (d.publicInput ω)) = 6) :
    let p := d.publicInput ω
    let bits := initialBits p
    let m := Oracle.eval (op q r (Exact.historyPins q.endpoint [])) bits
    let coins := fun j => (ordered d plan en a z ω)[j]?.getD []
    m.tag = 6 ∧ m.index = index r bits ∧ Same p m (atRound d plan a z ω x 0) ∧
    ∃ g sk, p.directory[m.index]? = some g ∧ d.server.credential (d.initial ω) g.key = some sk ∧
      feed d plan a ω x 1 = bits ++ (true :: octets sk) ∧
      ∀ st, query d.server (d.initial ω) p coins plan.slots st m =
        ({st with revealed := g.key :: st.revealed},true :: octets sk) := by
  have h := disclosure env hw hit done round (first_position env hw hit done) tag
    (first_projection env hw a x r)
  have eq : feed d plan a ω x 0 = initialBits (d.publicInput ω) := by
    simp only [feed,replies,List.take_zero,List.flatMap_nil,List.append_nil]
  rw [eq] at h
  exact h

private theorem extension (srv : Server S) (sc : Script) (s : S)
    (log : List (Call × Result)) (past : Bits) (mem : f ∈ frames srv sc s log past) :
    ∃ suffix : Bits, f.past = past ++ suffix := by
  induction sc generalizing s log past with
  | stop => simp [frames] at mem
  | client cmd next ih =>
    cases log with
    | nil => simp [frames] at mem
    | cons pair more =>
      obtain ⟨call,result⟩ := pair
      rw [frames] at mem
      split at mem
      · rw [List.mem_singleton.mp mem]
        exact ⟨[],(List.append_nil _).symm⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨[],(List.append_nil _).symm⟩
      obtain ⟨rest,eq⟩ := ih result s more _ tail
      exact ⟨_,eq.trans (List.append_assoc _ _ _)⟩
  | corrupt k next ih =>
    rw [frames] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨[],(List.append_nil _).symm⟩
    obtain ⟨rest,eq⟩ := ih _ s log _ tail
    exact ⟨_,eq.trans (List.append_assoc _ _ _)⟩
  | server id bs next ih =>
    rw [frames] at mem
    dsimp only at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨[],(List.append_nil _).symm⟩
    obtain ⟨rest,eq⟩ := ih _ _ log _ tail
    exact ⟨_,eq.trans (List.append_assoc _ _ _)⟩

public theorem public_projection (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (position : (positions d a ω x)[i]? = some f)
    (tag : ∀ j, j+2 ∈ cone r.code r.tag.toList → j < (initialBits (d.publicInput ω)).length)
    (arg : control r f.past = 6 → ∀ j, j+2 ∈ cone r.code r.argument →
      j < (initialBits (d.publicInput ω)).length) :
    Projects r (Exact.historyPins q.endpoint []) (feed d plan a ω x i) f.past := by
  obtain ⟨tail,ext⟩ := extension d.server (d.game.script a ω) (d.initial ω) x.log
    (initialBits (d.publicInput ω)) (List.mem_of_getElem? position)
  have agree (j : Nat) (lt : j < (initialBits (d.publicInput ω)).length) :
      wire (Exact.tape (Exact.historyPins q.endpoint []) (feed d plan a ω x i)) j =
        wire f.past j := by
    have lim := Nat.lt_of_lt_of_le lt (Registers.input_size env.cost hw)
    simp only [Exact.tape,Exact.historyPins,List.map_nil,List.append_nil,List.map_map]
    rw [wire,List.getElem?_map,List.getElem?_range lim,Option.map_some]
    change wire (feed d plan a ω x i) j = wire f.past j
    rw [feed,ext,wire,wire,List.getElem?_append_left lt,List.getElem?_append_left lt]
  exact ⟨fun j mem => agree j (tag j mem),fun yes j mem => agree j (arg yes j mem)⟩

end TlsAuthentication.Foundations.Signatures.Order.Source
