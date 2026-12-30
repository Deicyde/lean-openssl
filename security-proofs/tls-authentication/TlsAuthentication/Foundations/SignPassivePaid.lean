module

public import TlsAuthentication.Foundations.SignPassiveExample

/-!
# Paying for the passive-prefix compiler inside the unchanged game

A static per-position test can select affordable instructions without
any further assumptions about a deployment, its samples, or the API
responses. The global test in Cost.eligible also permits sharing spare
capacity across positions. Successful selection certifies only cost.
The semantic theorem separately uses the real passive trace and width.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

/-- This test evaluates only numerical recurrences on source registers.
It never constructs the exponentially expanded NAND expressions. -/
@[expose] public def select (q : Resources) (rs : Program) (width : Nat)
    (use : Nat → Bool) (i : Nat) : Bool :=
  let r := rs[i]?.getD Online.blank
  use i && decide (8*charge q width (rs.take i) r ≤ 64*r.size + 3*q.endpoint)

public theorem within_work (cost : Adequate d plan en q) (a : d.Attacker)
    (width : Nat) (use : Nat → Bool) (f : Online.Schedule d.limits q) :
    Oracle.Eligible (q.limits d.limits.rounds)
      (player a.val width (select q a.val width use) f) := by
  apply eligible cost
  apply local_budget cost
  intro i r present yes
  simp only [select,present,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact yes.2

/-- At an affordable position, the mixed player's actual instruction is
the checked prefix replay, with the same reply and chronological counter. -/
public theorem selected_reply (env : Conditional.Environment d plan en q)
    (width : Nat) (use : Nat → Bool) (f : Online.Schedule d.limits q)
    {ω : Ω} {x : Observation} {i : Nat} {r : Round} {frame : Source.Frame S}
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (pos : (Source.positions d a ω x)[i]? = some frame) (round : a.val[i]? = some r)
    (before : Prefix a.val (Source.positions d a ω x) i)
    (size : (initialBits (d.publicInput ω)).length = width)
    (notServer : Source.control r frame.past ≠ 5)
    (enabled : select q a.val width use i = true) :
    let p := player a.val width (select q a.val width use) f
    Oracle.Eligible (q.limits d.limits.rounds) p ∧
    ∃ c, p.queries[i]? = some c ∧
      let bits := feed d plan a ω x i
      let m := Oracle.eval c bits
      Source.Same (d.publicInput ω) m (Source.atRound d plan a z ω x i) ∧
        ∃ reply j k, feed d plan a ω x (i+1) = bits ++ reply ∧
          Answer d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
            (fun j => (ordered d plan en a z ω)[j]?.getD []) plan.slots j m k reply := by
  refine ⟨within_work env.cost a width use f, instruction q width (a.val.take i) r,?_,
    Passive.replay env hw hit done pos round before size notServer⟩
  rw [read_player _ _ _ _ round]
  simp only [slot,enabled,ite_true]

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
