module

public import TlsAuthentication.Foundations.SessionSealChannel
public import TlsAuthentication.Foundations.ServiceMassSession
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel

/-!
# Combining all channel guesses on a single generator replacement

The original prices include a separate record allowance for each direction
and verification attempt. A batch pays for at most 1520 possible offsets
and can use the rest for either comparison error.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Spec.TlsConn Channel SessionProduct
open Targets.Recorder (actual instrument)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {n : Nat} {e : Advantages} {f g : Rat}

public structure Programs (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources) (n : Nat) where
  test : EligiblePlayer q.generator
  hashes : HashPlayers Ω q
  routes : Fin (12 * plan.slots * (q.shares + 1)) → Route d plan q n

namespace Programs
variable (p : Programs d plan q n)

@[expose] public def hits (en : Enrollment Ω) (x : Draw Ω) :=
  (∃ i, TranscriptHash.Win (nonce x) (p.hashes i (x.1,suffix x)).val) ∨
    (∃ j, (p.routes j).success en false x)

@[expose] public noncomputable def fee (en : Enrollment Ω) (e : Advantages)
    (j : Fin (12 * plan.slots * (q.shares + 1))) :=
  let w := law d.law q n
  let r := p.routes j
  1520 * e.record + w.probability r.missedRecord + w.probability (r.missedKey en)

public theorem covered (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (game : ExtractedKey (q.limits 0) f g)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (record : RecordSecurity q.records e.record)
    (paid : ∀ j, p.fee en e j ≤ 2 * (attempts d.limits : Rat) * (e.finished + e.record)) :
    (law d.law q n).probability (p.hits en) + e.generator ≤
      sessionCost {e with exchange := g} plan.slots q.shares (attempts d.limits) := by
  let H := fun (i : Nat) (x : Draw Ω) => ∃ hi : i < 2,
    TranscriptHash.Win (nonce x) (p.hashes ⟨i,hi⟩ (x.1,suffix x)).val
  let C := fun (j : Nat) (x : Draw Ω) => ∃ hj : j < 12 * plan.slots * (q.shares + 1),
    (p.routes ⟨j,hj⟩).success en false x
  refine session_union (law d.law q n) _ H C {e with exchange := g}
    plan.slots q.shares (attempts d.limits) ?_ ?_ ?_
  · rintro x _ (⟨i,h⟩ | ⟨j,h⟩)
    · exact .inl ⟨i.val,i.isLt,i.isLt,h⟩
    · exact .inr ⟨j.val,j.isLt,j.isLt,h⟩
  · intro i hi
    refine hash_case_bound (e := e) ⟨nonceChallenge d.law q n (p.hashes ⟨i,hi⟩),?_⟩ hash
    rintro x _ ⟨_,win⟩
    exact win
  · intro j hj
    refine Rat.le_trans ?_ (Rat.le_trans ((p.routes ⟨j,hj⟩).cost (e := e) env game schedule record)
      (Rat.add_le_add_left.mpr (paid ⟨j,hj⟩)))
    apply Origins.event_le
    rintro x _ ⟨_,win⟩
    exact win

@[expose] public def real (en : Enrollment Ω) (u : Ω) :=
  Generator.Test d plan en u p.test.val false (List.replicate q.draws 0)

@[expose] public def ideal (en : Enrollment Ω) (x : Draw Ω) :=
  Generator.Test d plan en (project x) p.test.val true (Generator.tape x)

@[expose] public def lost (en : Enrollment Ω) (x : Draw Ω) :=
  p.ideal en x ∧ ¬ ShareCases.Mismatch d plan project Generator.tape x ∧ ¬ p.hits en x

public theorem simulated (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (record : RecordSecurity q.records e.record)
    (paid : ∀ j, p.fee en e j ≤ 2 * (attempts d.limits : Rat) * (e.finished + e.record)) :
    d.law.probability (p.real en) ≤ sessionCost e plan.slots q.shares (attempts d.limits) +
      (law d.law q n).probability (p.lost en) := by
  obtain ⟨fail,dist,nf,_,le,game,bad⟩ := ShareCases.product_bound env exchange
  have work := p.covered env hash game schedule record paid
  have joint := SessionProduct.product d.law q n (Nat.le_trans (by decide) env.cost.draws)
  have changeGame := (Generator.real_gap gen joint p.test.property (ref := List.replicate q.draws 0)
    List.length_replicate).1
  let w := law d.law q n
  let loss := ShareCases.Mismatch d plan project Generator.tape
  have separate : w.probability (p.ideal en) ≤
      (w.probability (p.hits en) + w.probability loss) + w.probability (p.lost en) := by
    refine Rat.le_trans (w.probability_le_add (Q := fun x => p.hits en x ∨ loss x) ?_)
      (Rat.add_le_add_right.mpr (Origins.event_union w (fun _ _ h => h) Rat.le_refl Rat.le_refl))
    intro x _ no yes
    exact Classical.byContradiction (fun miss => no
      ⟨yes,fun bad => miss (.inr bad),fun good => miss (.inl good)⟩)
  have pay := Rat.le_trans changeGame (Rat.add_le_add_right.mpr separate)
  rw [Rat.add_assoc _ _ e.generator,Rat.add_comm (w.probability (p.lost en)),← Rat.add_assoc,
    Rat.add_assoc _ _ e.generator,Rat.add_comm (w.probability loss),← Rat.add_assoc] at pay
  exact Rat.le_trans pay (Rat.add_le_add_right.mpr (Rat.le_trans (Rat.add_le_add_right.mpr work)
    (Rat.le_trans (Rat.add_le_add_left.mpr (bad n)) (ShareCases.charge nf le _ _ _))))

@[expose] public def missed (en : Enrollment Ω) (a : d.Attacker) (u : Ω) :=
  ServiceMass.Required d q a u ∧ ¬ p.real en u

public theorem residual (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (record : RecordSecurity q.records e.record)
    (paid : ∀ j, p.fee en e j ≤ 2 * (attempts d.limits : Rat) * (e.finished + e.record))
    (a : d.Attacker) :
    d.law.probability (ServiceMass.Required d q a) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) +
        (law d.law q n).probability (p.lost en) + d.law.probability (p.missed en a) := by
  refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.add_le_add_right.mpr
    (p.simulated env gen hash exchange schedule record paid))
  exact fun _ _ no yes => Classical.byContradiction (fun miss => no ⟨yes,miss⟩)

/-- Every remaining violation has a positive error for each complete
choice of programs. All three alternatives are measured on the game's
original laws, without a new trusted comparison. -/
public theorem uncovered (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (record : RecordSecurity q.records e.record)
    {a : d.Attacker} (x : ServiceMass.Excess d plan en q e a) :
    (∃ j, 2 * (attempts d.limits : Rat) * (e.finished + e.record) < p.fee en e j) ∨
      0 < (law d.law q n).probability (p.lost en) + d.law.probability (p.missed en a) := by
  by_cases expensive : ∃ j, 2 * (attempts d.limits : Rat) * (e.finished + e.record) < p.fee en e j
  · exact .inl expensive
  right
  apply Rat.not_le.mp
  intro small
  apply Rat.not_le.mpr x.underMeter
  have risk := p.residual env gen hash exchange schedule record
    (fun j => Rat.not_lt.mp (fun h => expensive ⟨j,h⟩)) a
  rw [Rat.add_assoc] at risk
  exact Rat.le_trans risk (by simpa only [Rat.add_zero] using
    (Rat.add_le_add_left (c := sessionCost e plan.slots q.shares (attempts d.limits))).mpr small)

end Programs
end TlsAuthentication.Foundations.Origins.SessionCut.Batch
