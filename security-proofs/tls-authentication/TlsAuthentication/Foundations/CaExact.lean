module

public import TlsAuthentication.Foundations.CaExactBound

/-!
# A quantitative obstruction on actual fresh, accepting executions

The bound holds for every family of projected rounds. The uncharged
remainder records the exact certificate field, issuer key, freshness,
denial and successful capture. It omits all metering failures. Failure
of the original authorization bound would force positive mass in this
remainder even after selecting any affordable list of trials and keys.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}
  {v : VerifiedImplementation d.address} {r : Recorder}

@[expose] public def Miss (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (r : Recorder) (a : d.Attacker) (m : Nat)
    (trials : Nat → Advice d → Trial d.limits) (keys : Advice d → List Key) (ω : Ω) : Prop :=
  ¬ Meter.Overrun d q.draws a ω ∧ ¬ Selected d plan en m trials keys ω ∧
  d.game.AtFlight r a (fun p _ _ _ w =>
    ¬ p.Allows p.cfg.host w.key ∧ ∃ raw k, AtOffset w.certificate.body.items raw ∧
      (en.book ω).ForgeryUnder raw k ∧ k ∉ keys (advice d plan ω) ∧
      ∀ j, j < m → (trials j (advice d plan ω)).candidate
        (authorityInput d.game en.book ω) ≠ raw) ω

public theorem denied_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (r : Recorder) (a : d.Attacker) (m : Nat) (trials : Nat → Advice d → Trial d.limits)
    (keys : Advice d → List Key) (n : Nat) (len : ∀ z, (keys z).length ≤ n) :
    d.law.probability (d.game.AtFlight r a (fun p _ _ _ w => ¬ p.Allows p.cfg.host w.key)) ≤
      ((m : Rat) * e.authority + (n : Rat) * keyMassLimit +
        d.law.probability (Miss d plan en q r a m trials keys)) +
      worst d (Meter.Overrun d q.draws) := by
  have covered := selected_bound env ca m trials keys n len
  have sum := Rat.add_le_add_right (c := d.law.probability (Miss d plan en q r a m trials keys))
    |>.mpr covered
  have partition := d.law.probability_le_add
    (P := fun ω => Selected d plan en m trials keys ω ∨ Miss d plan en q r a m trials keys ω)
    (Q := Selected d plan en m trials keys) (Bad := Miss d plan en q r a m trials keys)
    (fun _ _ no hit => hit.resolve_right no)
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr (Rat.le_trans partition sum))
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  rintro ω hw within ⟨view,done,yes,fresh,last,t,b,w,cap,denied⟩
  by_cases selected : Selected d plan en m trials keys ω
  · exact Or.inl selected
  obtain ⟨raw,inside,valid⟩ := captured_forgery env.trust env.clock hw cap denied
  obtain ⟨k,under⟩ := (forgery_iff _ _).mp valid
  refine Or.inr ⟨within,selected,view,done,yes,fresh,last,t,b,w,cap,denied,
    raw,k,inside,under,?_,?_⟩
  · intro listed
    obtain ⟨der,mem,issuer,_,decode,key,_⟩ := under
    exact selected (Or.inr ⟨k,listed,der,mem,issuer,decode,key⟩)
  · intro j hj eq
    exact selected (Or.inl ⟨j,hj,by rw [Hit,eq]; exact valid⟩)

/-- A failure forces a single network program whose uncharged mass exceeds
the unused allowance for *every* family, including advice-dependent ones. -/
public theorem obstruction (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (bad : ¬ d.game.AuthorizationBound r (budget d v plan q e)) :
    ∃ a : d.Attacker, ∀ (m : Nat) (trials : Nat → Advice d → Trial d.limits)
      (keys : Advice d → List Key) (n : Nat), (∀ z, (keys z).length ≤ n) →
      e.issuance < (m : Rat) * e.authority + (n : Rat) * keyMassLimit +
        d.law.probability (Miss d plan en q r a m trials keys) := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro a
  apply Classical.byContradiction
  intro excessive
  apply no
  refine ⟨a,?_⟩
  intro m trials keys n len
  apply Rat.not_le.mp
  intro low
  exact excessive (Rat.le_trans (denied_bound env ca r a m trials keys n len)
    (Rat.add_le_add_right.mpr low))

/-- A family may mix literal, game-visible and computed candidates.
A source of such a candidate need not be the whole delivered body. -/
public theorem authorization (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder)
    (cover : ∀ a : d.Attacker, ∃ (m : Nat) (trials : Nat → Advice d → Trial d.limits)
      (keys : Advice d → List Key) (n : Nat), (∀ z, (keys z).length ≤ n) ∧
      (m : Rat) * e.authority + (n : Rat) * keyMassLimit ≤ e.issuance ∧
      ∀ ω, d.law.support ω → ¬ Miss d plan en q r a m trials keys ω) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,hard⟩ := obstruction env ca bad
  obtain ⟨m,trials,keys,n,len,price,empty⟩ := cover a
  have high := hard m trials keys n len
  rw [d.law.probability_congr (Q := fun _ => False)
    (fun ω hw => iff_false_intro (empty ω hw)),d.law.probability_false,Rat.add_zero] at high
  exact Rat.not_le.mpr high price

end TlsAuthentication.Foundations.Authority.Exact
