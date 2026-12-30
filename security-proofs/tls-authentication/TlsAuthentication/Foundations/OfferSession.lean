module

public import TlsAuthentication.Foundations.OfferTable
public import TlsAuthentication.Foundations.ServiceMassSession
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game

/-! # A charged comparison for actual session divergences

Use a single row per supported divergence. Matching a row under replacement
identifies the exchange inputs despite different host grids. The remaining
ideal event keeps the exact signed flight for the hash and Finished games.
-/

namespace TlsAuthentication.Foundations.Generator.Offer
open Targets Composition Experiment Circuit Spec.TlsConn Recorder.Progress Origins
open SessionProduct (project law Draw)
open scoped Classical

attribute [local irreducible] Oracle.eval
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {u : Ω} {k : Nat} {e : Advantages}

@[expose] public def Seen (d : Deployment Ω S) (q : Resources) (a : d.Attacker)
    (u : Ω) (xs : List Reply) :=
  ¬ Meter.Overrun d q.draws a u ∧
  ∃ v last t b w,
    Composition.execute (spec d.address) (d.game.sample a u).input = .done v ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) v last t b w ∧
    Divergence (d.game.publicInput u) (d.game.log a u v) last b w ∧
    xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput u).cfg

@[expose] public noncomputable def rowReplies (d : Deployment Ω S) (q : Resources)
    (a : d.Attacker) (u : Ω) :=
  if h : ∃ xs, Seen d q a u xs then h.choose else []

private theorem chosen (hit : ServiceMass.Required d q a u) :
    Seen d q a u (rowReplies d q a u) := by
  obtain ⟨within,v,done,_,_,last,t,b,w,cap,div⟩ := hit
  obtain ⟨xs,pre,demand⟩ := offer_prefix cap
  have h : ∃ xs, Seen d q a u xs := ⟨xs,within,v,last,t,b,w,done,cap,div,pre,demand⟩
  rw [rowReplies,dite_eq_left h]
  exact h.choose_spec

@[expose] public noncomputable def table (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) : List Bits :=
  Oracle.Packed.keys d.law (fun u => sent d plan en u (rowReplies d q a u))
    (ServiceMass.Required d q a)

public theorem captured (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) :
    d.law.probability (ServiceMass.Required d q a) ≤
      d.law.probability (OfferReal d plan en q a (final q (table d plan en q a))) := by
  apply Origins.event_le
  intro u hu hit
  obtain ⟨within,v,last,t,b,w,done,cap,_,pre,demand⟩ := chosen hit
  refine ⟨within,v,last,t,b,w,done,cap,_,pre,demand,(accept _).mpr ?_⟩
  exact ⟨_,(Oracle.Packed.mem_keys _ _ _).mpr ⟨u,hu,rfl,hit⟩,fun _ _ => rfl⟩

@[expose] public def Pending (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) : Prop :=
  ∃ u xs n v last t b w,
    d.law.support u ∧ ServiceMass.Required d q a u ∧
    ReplayInput.Same (sent d plan en u xs) (supplied d plan en (project x) n (tape x)) ∧
    Composition.execute (spec d.address) (d.game.sample a u).input = .done v ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) v last t b w ∧
    Divergence (d.game.publicInput u) (d.game.log a u v) last b w ∧
    xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput u).cfg ∧
    ∃ op peer c, Signed (d.game.log a u v) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      (DigestEvent b w peer c ∨ NewShare (d.publicInput u).cfg b t ∨
        (ChangedFinished w peer ∧ Paired d q x op.sid b w peer))

public theorem classify (env : Conditional.Environment d plan en q)
    {x : Draw Ω} (hx : (law d.law q k).support x)
    (yes : OfferIdeal d plan en q (final q (table d plan en q a)) (project x) (tape x)) :
    ShareCases.Mismatch d plan project tape x ∨ Pending d plan en q a x := by
  obtain ⟨g,_,test⟩ := yes
  have hv := ((SessionProduct.support d.law q k x).mp hx).1
  obtain ⟨key,mem,same⟩ := read env hv test
  obtain ⟨u,hu,rfl,hit⟩ := (Oracle.Packed.mem_keys _ _ _).mp mem
  obtain ⟨within,v,last,t,b,w,done,cap,div,pre,demand⟩ := chosen hit
  obtain ⟨op,peer,c,signed,eq,lt,cases⟩ :=
    selected_offer hx env hu within done cap div pre demand same
  by_cases bad : ShareCases.Mismatch d plan project tape x
  · exact .inl bad
  refine .inr ⟨u,_,_,v,last,t,b,w,hu,hit,same,done,cap,div,pre,demand,op,peer,c,signed,eq,lt,?_⟩
  exact cases.imp_right fun other => other.imp_right fun last => last.resolve_left bad

public theorem session (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (fits : price q (table d plan en q a) ≤ q.work) (k : Nat) :
    d.law.probability (ServiceMass.Required d q a) ≤
      (law d.law q k).probability (Pending d plan en q a) +
        (plan.slots : Rat) * (((q.shares + 1 : Nat) : Rat) * (e.exchange + e.exchange)) +
        e.generator := by
  have joint := SessionProduct.product d.law q k (Nat.le_trans (by decide) env.cost.draws)
  have transfer := offer_game env gen joint a (Nat.le_trans (priced q _) fits)
  obtain ⟨f,g,_,ng,le,_,bound⟩ := ShareCases.product_bound env exchange
  have fl := (Rat.add_le_add_left (c := f)).mpr ng
  rw [Rat.add_zero] at fl
  have small : f ≤ e.exchange := Rat.le_trans fl le
  refine Rat.le_trans (captured d plan en q a) (Rat.le_trans transfer
    (Rat.add_le_add_right.mpr (Origins.event_union _ (fun x hx h =>
      (classify env hx h).symm) Rat.le_refl (Rat.le_trans (bound k) ?_))))
  exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.add_le_add_left.mpr small) (Rat.add_le_add_right.mpr small))
    Rat.natCast_nonneg) Rat.natCast_nonneg

end TlsAuthentication.Foundations.Generator.Offer
