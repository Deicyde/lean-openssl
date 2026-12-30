module

public import TlsAuthentication.Foundations.CaExecReduction
import all TlsAuthentication.Foundations.Randomness

/-! # One known position of the reconstructed Certificate

This supplies a separate implementation of the original offset function
on the required inputs. Neither selection from the support nor a trace
recorder occurs in the function being compiled.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)
variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}

open BitsTest
variable {i depth base : Nat} {e : Advantages} {r : Recorder}

@[expose] public def offsetAnswer (addr : Vector UInt8 4) (l : Limits)
    (plan : ServicePlan S) (sign : Signer) (program : Program) (width : Nat)
    (tape : Bytes) (grid : Observed.Grid l) (i : Nat) (input : Bits) : Bytes :=
  candidateAt ((certificate addr l plan sign program width tape grid input).getD []) i

public theorem offset_eq (env : Conditional.Environment d plan en q)
    {body : Bytes} (hw : d.law.support ω) (delivery : Delivered d plan q a z ω body) :
    offsetAnswer d.address d.limits plan d.server.sign a.val en.signWidth z.1 z.2 i
      (authorityInput d.game en.book ω) = candidateAt body i ∧
    Stream.answer d plan en a z (wire (authorityInput d.game en.book ω)) i = candidateAt body i := by
  obtain ⟨fixed,_,view,done,yes,last,t,b,w,cap,rfl⟩ := delivery
  refine ⟨?_,Stream.answer_exact env hw fixed done yes cap i⟩
  rw [offsetAnswer,certificate_eq env hw fixed done yes cap]
  rfl

public abbrev Row (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) :=
  {u : Ω // d.law.support u ∧ ∃ body, EdgeRow d plan en q a z i u body}

@[expose] public def tapeAt (u : Row d plan en q a z i) :=
  authorityInput d.game en.book u.val

@[expose] public def fieldAt (u : Row d plan en q a z i) :=
  offsetAnswer d.address d.limits plan d.server.sign a.val en.signWidth z.1 z.2 i (tapeAt u)

public theorem compiled (env : Conditional.Environment d plan en q)
    (paid : Affordable q (16384-(i+3)) depth base)
    (easy : Testable depth base (tapeAt (d := d) (plan := plan) (en := en) (q := q)
      (a := a) (z := z) (i := i)) (bytes (16384-(i+3)) fieldAt)) :
    Stream.Compiled d plan en q a z i := by
  have small (u : Row d plan en q a z i) : (tapeAt u).length ≤ q.endpoint :=
    Nat.le_trans (Nat.le_add_right _ _) (env.cost.size.material u.val u.property.1)
  have len (u : Row d plan en q a z i) : (fieldAt u).length ≤ 16384-(i+3) := by
    obtain ⟨body,hit⟩ := u.property.2
    have eq : fieldAt u = candidateAt body i := (offset_eq env u.property.1 hit.1).1
    rw [eq]
    obtain ⟨_,_,_,done,_,_,_,_,_,cap,rfl⟩ := hit.1
    exact candidate_fits (Recorder.captured_cap (Recorder.actual_advances _ _) done cap)
  obtain ⟨op,size,right⟩ := build_answer env paid (by omega) small len easy
  refine ⟨op,size,?_⟩
  intro u hw body edge
  have pair := offset_eq (i := i) env hw edge.1
  exact (right ⟨u,hw,body,edge⟩).trans (pair.1.trans pair.2.symm)

public theorem excess_conflict (env : Conditional.Environment d plan en q)
    (high : Exact.Excess d plan en q e a z i) (paid : Affordable q (16384-(i+3)) depth base) :
    Difficult depth base (tapeAt (d := d) (plan := plan) (en := en) (q := q)
      (a := a) (z := z) (i := i)) (bytes (16384-(i+3)) fieldAt) :=
  difficult_iff.mpr fun easy => (high.cost env).2.2 (compiled env paid easy)

end TlsAuthentication.Foundations.Authority.Machine
