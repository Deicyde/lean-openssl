module

public import TlsAuthentication.Foundations.SignPassiveCompile

/-!
# The signing oracle after any passive prefix of the real client

Given the boundary of the public input, the instruction is fixed from
the program alone. It computes every preceding API reply using gates,
then evaluates the original next round and forwards the raw disclosure
index. The prefix length, client command arguments, packet values and
disclosure keys do not enter as samples in the circuit construction.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Source Authority

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f : Frame S} {width : Nat}

@[expose] public def instruction (q : Resources) (width : Nat) (rs : Program) (r : Round) :=
  op q (synth width rs r) (Exact.historyPins (q.endpoint*q.endpoint) [])

public theorem read (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (pos : (positions d a ω x)[i]? = some f) (round : a.val[i]? = some r)
    (before : Prefix a.val (positions d a ω x) i)
    (size : (initialBits (d.publicInput ω)).length = width) :
    let bits := feed d plan a ω x i
    let m := Oracle.eval (instruction q width (a.val.take i) r) bits
    (control r f.past < 7 → m.tag = if control r f.past = 6 then 6 else 7) ∧
    (control r f.past = 6 → index r f.past ≤ q.endpoint → m.index = index r f.past) := by
  obtain ⟨history,padded⟩ := prior env hw hit done pos round before
  let input := feed d plan a ω x i
  have room : width ≤ input.length := by
    unfold input
    rw [padded,List.length_append,size]
    omega
  have pub : input.take width = initialBits (d.publicInput ω) := by
    unfold input
    rw [padded,← size,List.take_left]
  obtain ⟨tag,idx⟩ := synth_ok width (a.val.take i) r input room
  rw [pub,← history] at tag idx
  have len : input.length ≤ q.endpoint*q.endpoint := Online.feed_length env hw hit done i
  have out := projected (q := q) len (identity_projection (synth width (a.val.take i) r) len)
  dsimp only at out
  rw [tag,idx] at out
  exact out

public theorem replay (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (pos : (positions d a ω x)[i]? = some f) (round : a.val[i]? = some r)
    (before : Prefix a.val (positions d a ω x) i)
    (size : (initialBits (d.publicInput ω)).length = width)
    (notServer : control r f.past ≠ 5) :
    let bits := feed d plan a ω x i
    let m := Oracle.eval (instruction q width (a.val.take i) r) bits
    Same (d.publicInput ω) m (atRound d plan a z ω x i) ∧
      ∃ reply j k, feed d plan a ω x (i+1) = bits ++ reply ∧
        Answer d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
          (fun j => (ordered d plan en a z ω)[j]?.getD []) plan.slots j m k reply := by
  obtain ⟨reply,dispatch,next,j,k,observed⟩ := Source.actual env hw hit done round pos
  obtain ⟨tag,idx⟩ := read env hw hit done pos round before size
  have same : Same (d.publicInput ω)
      (Oracle.eval (instruction q width (a.val.take i) r) (feed d plan a ω x i))
      (atRound d plan a z ω x i) := by
    generalize act : atRound d plan a z ω x i = n at dispatch ⊢
    cases dispatch with
    | client small =>
      rw [ite_eq_right (by omega)] at tag
      exact Same.idle (tag (by omega))
    | server t => contradiction
    | reveal g active found =>
      have limit := directory_length env.cost hw
      have below := (List.getElem?_eq_some_iff.mp found).choose
      rw [ite_eq_left active] at tag
      exact disclose_same (secret := d.server.credential (d.initial ω) g.key)
        found (tag (by omega)) (idx active (by omega))
  exact ⟨same,reply,j,k,next,same.answer observed⟩

end TlsAuthentication.Foundations.Signatures.Order.Passive
