module

public import TlsAuthentication.Foundations.CaSynthesisBytes
public import TlsAuthentication.Foundations.CompiledPolicy

/-!
# Synthesizing one charged CA instruction from local byte dependencies

For a fixed attacker, independent advice and offset, two supported rows
agreeing on a byte's chosen input wires must agree on that output byte
whenever both packets contain it. Different bytes need not share any wires.
The dependency condition concerns only packet bytes, not game players or
probabilities. The circuit pays for *all* byte tables in a single instruction.
-/

namespace TlsAuthentication.Foundations.Authority.Columns
open Targets Composition Experiment Circuit Lookup Extract Spec.TlsConn
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {i n k : Nat}

/-- The packet can end early. Its padding has no semantic obligations. -/
@[expose] public def LocalBytes (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat)
    (pack : Bytes → Bytes) (n k : Nat) : Prop :=
  ∀ j, j < n → ∃ indices : List Nat,
    (∀ t ∈ indices, t < q.endpoint) ∧ indices.length ≤ k ∧
    ∀ u v, d.law.support u → d.law.support v →
      batchView d en indices u = batchView d en indices v →
    ∀ x y, EdgeRow d plan en q a z i u x → EdgeRow d plan en q a z i v y →
    ∀ (hx : j < (pack x).length) (hy : j < (pack y).length), (pack x)[j] = (pack y)[j]

/-- Count all NAND operands, output addresses and extraction overhead.
The maximum address includes the *sum* of all table gate counts. -/
@[expose] public def charge (width n k : Nat) : Nat := price width n (n * byteGates k)

@[expose] public def Feasible (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) : Prop :=
  ∃ (n k : Nat) (pack : Bytes → Bytes), charge q.endpoint n k ≤ q.work ∧
    (∀ ω, d.law.support ω → ∀ body, EdgeRow d plan en q a z i ω body →
      (pack body).length ≤ n ∧ candidateAt (pack body) 0 = candidateAt body i) ∧
    LocalBytes d plan en q a z i pack n k

public theorem LocalBytes.synthesize {pack : Bytes → Bytes}
    (h : LocalBytes d plan en q a z i pack n k) :
    ∃ r : Replay, r.size + 54 ≤ charge q.endpoint n k ∧
      ∀ ω, d.law.support ω → ∀ body, EdgeRow d plan en q a z i ω body →
        (pack body).length ≤ n → pack body <+: r.bytes (authorityInput d.game en.book ω) := by
  have each : ∀ j, j < n → ∃ f : Bits → UInt8,
      (∃ r, Bounds r q.endpoint 1 (byteGates k) ∧ ∀ b, r.bytes b = [f b]) ∧
      ∀ ω, d.law.support ω → ∀ body, EdgeRow d plan en q a z i ω body →
      ∀ hj : j < (pack body).length, f (authorityInput d.game en.book ω) = (pack body)[j] := by
    intro j hj
    obtain ⟨indices,bounded,narrow,stable⟩ := h j hj
    let R := fun (key : Bits) (value : UInt8) => ∃ ω, d.law.support ω ∧
      batchView d en indices ω = key ∧ ∃ body, EdgeRow d plan en q a z i ω body ∧
      ∃ hj : j < (pack body).length, (pack body)[j] = value
    let pick := fun key => if h : ∃ v, R key v then h.choose else 0
    refine ⟨fun b => pick (indices.map (wire b)),one indices bounded narrow pick,?_⟩
    intro ω hw body edge inside
    let key := batchView d en indices ω
    have mem : ∃ v, R key v := ⟨_,ω,hw,rfl,body,edge,inside,rfl⟩
    change pick key = _
    rw [show pick key = mem.choose by exact dite_eq_left mem]
    obtain ⟨u,hu,equal,x,hit,hx,val⟩ := mem.choose_spec
    exact val.symm.trans (stable u ω hu hw equal x body hit edge hx inside)
  let f := fun j => if hj : j < n then (each j hj).choose else fun _ => 0
  obtain ⟨r,bounds,correct⟩ := combine (n := n) (w := q.endpoint) (limit := byteGates k) f
    (fun j hj => by rw [show f j = (each j hj).choose by exact dite_eq_left hj]
                    exact (each j hj).choose_spec.1)
  refine ⟨r,bounds.price_le,?_⟩
  intro ω hw body edge len
  rw [correct]
  apply List.prefix_iff_getElem?.mpr
  intro j hj
  have le := Nat.lt_of_lt_of_le hj len
  simp only [List.getElem?_map,List.getElem?_range le,Option.map_some,Option.some.injEq,
    f,dite_eq_left le]
  exact (each j le).choose_spec.2 ω hw body edge hj

public theorem Feasible.compiled (h : Feasible d plan en q a z i)
    (env : Conditional.Environment d plan en q) :
    Stream.Compiled d plan en q a z i := by
  obtain ⟨n,k,pack,price,ok,dep⟩ := h
  obtain ⟨r,bound,correct⟩ := dep.synthesize
  refine ⟨(r.player 0).final,by rw [Replay.final_size]; exact Nat.le_trans (r.work_le 0) (Nat.le_trans bound price),?_⟩
  intro ω hw body hit
  obtain ⟨len,candidate⟩ := ok ω hw body hit
  have same := r.correct_of_nonempty 0 _ (correct ω hw body hit len)
    (by rw [candidate]; exact hit.2.2.nonempty)
  rw [candidate] at same
  obtain ⟨⟨fixed,_,view,done,yes,last,t,b,w,cap,rfl⟩,_,_⟩ := hit
  exact same.trans (Stream.answer_exact env hw fixed done yes cap i).symm

public theorem calibrated_price :
    charge Calibration.resources.endpoint 16384 27 ≤ Calibration.resources.work ∧
    Calibration.resources.work < charge Calibration.resources.endpoint 16384 28 := by
  decide +kernel

public theorem calibrated {a : d.Attacker}
    (h : LocalBytes d plan en Calibration.resources a z i (fun x => x.drop i) 16384 27) :
    Feasible d plan en Calibration.resources a z i := by
  refine ⟨16384,27,(fun x => x.drop i),calibrated_price.1,?_,h⟩
  intro ω _ body edge
  obtain ⟨_,_,_,done,_,_,_,_,_,cap,rfl⟩ := edge.1
  have := Recorder.captured_cap (Recorder.actual_advances _ _) done cap
  exact ⟨by rw [List.length_drop]; omega,by rw [candidateAt,List.drop_zero]; rfl⟩

end TlsAuthentication.Foundations.Authority.Columns
