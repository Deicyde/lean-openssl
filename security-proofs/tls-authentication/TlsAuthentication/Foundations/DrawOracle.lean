module

public import TlsAuthentication.Foundations.DrawPath
public import TlsAuthentication.Foundations.GeneratorProbe
import all tls.Random
import all HostComp

/-!
# The game run for a recorded sequence of generator requests

For an adaptive program we prove correspondence at each successive
public input. The two executions may follow different query paths.
A statement on one path makes no assumption about the next instruction
when the preceding public response changes.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Circuit

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω}
  {g next last : Spec.TlsConn.Rng} {part used : Nat} {x : Receipt}
  {rs : List Receipt} {tape : Bytes} {replace : Bool}

attribute [local irreducible] Spec.TlsConn.Rng.draw

@[expose] public def answer (x : Receipt) (replace : Bool) (tape : Bytes) : Bits :=
  true :: octets (if replace then tape.take x.count else x.answer)

public theorem reply {m : Recorder.Count} (pos : 0 < x.part)
    (order : part ≤ x.part) (limit : x.part ≤ d.limits.rounds)
    (draw : (g.draw ⟨d.address,(d.publicInput ω).epoch⟩ x.source x.count).run.runFrom
      (d.host ω x.part) (fun op => if op = .randomByte then
        (if x.part = part then used else 0) else 0) = (some (x.answer,next),m))
    (fits : m .randomByte ≤ d.limits.bytesPerPart) (space : x.count ≤ tape.length)
    (replace : Bool) :
    query d ω replace ⟨g,part,used,tape,false⟩ x.move =
      (⟨next,x.part,m .randomByte,tape.drop x.count,false⟩,answer x replace tape) := by
  obtain ⟨k,src,n,bs⟩ := x
  cases src <;> simp only at pos order limit draw space <;>
    simp [query, Receipt.move, answer,Nat.ne_of_gt pos,Nat.not_lt.mpr order,
      Nat.not_lt.mpr limit,draw,Nat.not_lt.mpr fits,Nat.not_lt.mpr space]

/-- A sequence of public move and reply equalities. No invocation of
the generator or assumption on private oracle state is part of this test. -/
public inductive Emits (replace : Bool) :
    Bytes → Bits → List Oracle.Instruction → List Receipt → Bits → Prop where
  | nil {tape past} : Emits replace tape past [] [] past
  | cons {tape past final} {u : Oracle.Instruction} {later} {x : Receipt} {xs}
      (request : Oracle.eval u past = x.move)
      (tail : Emits replace (tape.drop x.count) (past ++ answer x replace tape) later xs final) :
      Emits replace tape past (u :: later) (x :: xs) final

public theorem Emits.count {past final : Bits} {us : List Oracle.Instruction}
    (h : Emits replace tape past us rs final) : us.length = rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

@[expose] public def advance (d : Deployment Ω S) (ω : Ω) (replace : Bool)
    (prior : State × Bits) (u : Oracle.Instruction) : State × Bits :=
  let (next,reply) := query d ω replace prior.1 (Oracle.eval u prior.2)
  (next,prior.2 ++ reply)

public theorem Served.run (ok : Served d ω g part used rs last)
    {past final : Bits} {us : List Oracle.Instruction}
    (space : volume rs ≤ tape.length) (chosen : Emits replace tape past us rs final) :
    ∃ j n, us.foldl (advance d ω replace) (⟨g,part,used,tape,false⟩,past) =
      (⟨last,j,n,tape.drop (volume rs),false⟩,final) := by
  induction ok generalizing tape past us with
  | nil =>
    cases chosen
    exact ⟨_,_,rfl⟩
  | @ask g next last part used x xs m pos order limit draw fits _ ih =>
    cases chosen with
    | @cons _ _ _ u later _ _ request tail =>
      change x.count + volume xs ≤ tape.length at space
      have step := reply pos order limit draw fits
        (show x.count ≤ tape.length by omega) replace
      have enough : volume xs ≤ (tape.drop x.count).length := by rw [List.length_drop]; omega
      obtain ⟨j,n,run⟩ := ih enough tail
      refine ⟨j,n,?_⟩
      rw [List.foldl_cons,show advance d ω replace (⟨g,part,used,tape,false⟩,past) u =
        (⟨next,x.part,m .randomByte,tape.drop x.count,false⟩,past ++ answer x replace tape)
        by simp only [advance,request,step],run,List.drop_drop]
      rfl

public theorem Served.oracle (ok : Served d ω g part used rs last)
    {past final : Bits} {player : Oracle.Player}
    (space : volume rs ≤ tape.length)
    (chosen : Emits replace tape past player.queries rs final) :
    ∃ j n, Oracle.run player past (query d ω replace) ⟨g,part,used,tape,false⟩ =
      (⟨last,j,n,tape.drop (volume rs),false⟩,Oracle.eval player.final final) := by
  obtain ⟨j,n,run⟩ := ok.run space chosen
  refine ⟨j,n,?_⟩
  unfold Oracle.run
  unfold advance at run
  rw [run]

public theorem Served.test {plan : ServicePlan S} {en : Enrollment Ω}
    {player : Oracle.Player} {bits : Bits}
    (ok : Served d ω g 0 0 rs last)
    (setup : (Spec.TlsConn.Rng.setup ⟨d.address,(d.publicInput ω).epoch⟩
      (d.publicInput ω).cfg).run.run (d.host ω 0) = .done g)
    (space : volume rs ≤ tape.length)
    (chosen : Emits replace tape (Probe.aux d plan en ω) player.queries rs bits) :
    Test d plan en ω player replace tape ↔ Oracle.guess (Oracle.eval player.final bits) := by
  obtain ⟨_,_,run⟩ := ok.oracle (player := player) space chosen
  simp only [Test,setup]
  unfold Probe.aux at run
  rw [run]

end TlsAuthentication.Foundations.Generator
