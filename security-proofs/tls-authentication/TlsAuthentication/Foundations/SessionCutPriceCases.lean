module

public import TlsAuthentication.Foundations.SessionCutBound
public import TlsAuthentication.Foundations.ServiceMassSession
import all TlsAuthentication.Foundations.SessionUnion

/-!
# Charging the record-only cut on the actual law

The three component prices sum to the original session price. A large
union forces one component above its own price, without any disjointness
assumption. The component events still require actual divergence and
exclude over-budget runs, so unrelated successes cannot inflate counts.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Targets.Recorder Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker}

public inductive Kind where
  | prefixHash
  | exchange
  | record

/-- Keep the original allocation, including its unused Finished allowance
in the last component. This is just arithmetic on the given budget. -/
@[expose] public def fee (e : Advantages) (slots shares tests : Nat) (j : Kind) : Rat :=
  let count : Rat := 12 * (slots : Rat) * (shares + 1 : Nat)
  match j with
  | .prefixHash => e.generator + 2 * e.hash
  | .exchange => count * e.exchange
  | .record => count * (e.schedule + (2 * (tests : Rat)) * (e.finished + e.record))

public theorem fee_sum (e : Advantages) (slots shares tests : Nat) :
    let f := fee e slots shares tests
    f .prefixHash + (f .exchange + f .record) = sessionCost e slots shares tests := by
  dsimp only [fee,sessionCost]
  rw [← Rat.mul_add, Rat.add_assoc e.exchange]

@[expose] public def Under (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (ω : Ω) : Prop :=
  ¬ Meter.Overrun d q.draws a ω ∧ Event d.game plan (instrument actual) a ω

@[expose] public def Piece (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (j : Kind) (ω : Ω) : Prop :=
  ServiceMass.Required d q a ω ∧
  ∃ v, execute (spec d.address) (d.game.sample a ω).input = .done v ∧
    (Call.connect, Result.ret 1) ∈ v.log ∧ Fresh (d.publicInput ω) (d.game.log a ω v) ∧
    ∃ last t b w, Captured (instrument actual) d.address (d.game.sample a ω) v last t b w ∧
    b.Binds w ∧ (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key ∧
    ∃ op peer c, Signed (d.game.log a ω v) op peer c ∧ op.key = w.key ∧ op.sid < plan.slots ∧
      match j with
      | .prefixHash => PrefixHit b w peer c
      | .exchange => ExchangeFailed t (d.server.ephemeral (d.initial ω) op.sid)
      | .record => RecordHit v last (d.game.log a ω v) op.sid peer b c

public theorem under (env : Conditional.Environment d plan en q) (a : d.Attacker) :
    d.law.probability (ServiceMass.Required d q a) ≤ d.law.probability (Under d plan q a) := by
  have witness := actual_recording d env.clock env.framing
  exact event_le d.law (fun _ hw hit => ⟨hit.1,cover env.server witness.records hw hit.2⟩)

private theorem split (env : Conditional.Environment d plan en q) (a : d.Attacker) :
    let p := fun j => d.law.probability (Piece d plan q a j)
    d.law.probability (ServiceMass.Required d q a) ≤
      p .prefixHash + (p .exchange + p .record) := by
  let alt := fun ω => Piece d plan q a .exchange ω ∨ Piece d plan q a .record ω
  have witness := actual_recording d env.clock env.framing
  refine event_union d.law (R := alt) ?_ Rat.le_refl
    (event_union d.law (P := alt) (fun _ _ h => h) Rat.le_refl Rat.le_refl)
  intro ω hw hit
  obtain ⟨v,done,ok,fresh,last,t,b,w,cap,bound,allowed,op,peer,c,signed,key,lt,cases⟩ :=
    cover env.server witness.records hw hit.2
  rcases cases with hash | exchange | record
  · exact .inl ⟨hit,v,done,ok,fresh,last,t,b,w,cap,bound,allowed,op,peer,c,signed,key,lt,hash⟩
  · exact .inr (.inl ⟨hit,v,done,ok,fresh,last,t,b,w,cap,bound,allowed,op,peer,c,signed,key,lt,exchange⟩)
  · exact .inr (.inr ⟨hit,v,done,ok,fresh,last,t,b,w,cap,bound,allowed,op,peer,c,signed,key,lt,record⟩)

public theorem high_piece (env : Conditional.Environment d plan en q)
    (excess : ServiceMass.Excess d plan en q e a) :
    ∃ j, fee e plan.slots q.shares (attempts d.limits) j < d.law.probability (Piece d plan q a j) := by
  apply Classical.byContradiction
  intro no
  have le (j : Kind) : d.law.probability (Piece d plan q a j) ≤
      fee e plan.slots q.shares (attempts d.limits) j :=
    Rat.not_lt.mp (fun large => no ⟨j,large⟩)
  apply Rat.not_le.mpr excess.underMeter
  rw [← fee_sum]
  exact Rat.le_trans (split env a) (Rat.le_trans (Rat.add_le_add_right.mpr (le .prefixHash))
    (Rat.add_le_add_left.mpr (Rat.le_trans (Rat.add_le_add_right.mpr (le .exchange))
      (Rat.add_le_add_left.mpr (le .record)))))

end TlsAuthentication.Foundations.Origins.SessionCut
