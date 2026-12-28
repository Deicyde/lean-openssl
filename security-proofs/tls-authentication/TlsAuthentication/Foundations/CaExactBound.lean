module

public import TlsAuthentication.Foundations.CaExactCost

/-!
# The probability mass covered by network rounds on visible data

No replay condition is assumed here. We bound the event that any one
of a chosen family of packet fields verifies as a new CA message. Each
trial can use a different round, input layout and field offset. A second
bound allows a dictionary of issuer keys. Both choices may depend on
the independent advice.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Composition Experiment Circuit Extract Spec.TlsConn

public structure Trial (l : Limits) where
  round : Round
  pins : List Nat
  offset : Nat
  size : round.size ≤ l.work
  allowed : Admissible pins

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {l : Limits}

@[expose] public def Trial.candidate (s : Trial l) (input : Bits) : Bytes :=
  candidateAt (Oracle.payload (gates (tape s.pins input) s.round.code) s.round) s.offset

@[expose] public def Hit (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (s : Advice d → Trial d.limits) (ω : Ω) : Prop :=
  (en.book ω).Forgery ((s (advice d plan ω)).candidate (authorityInput d.game en.book ω))

public theorem hit_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (s : Advice d → Trial d.limits) :
    d.law.probability (Hit d plan en s) ≤ e.authority := by
  let player := fun z => (replay (s z).pins (s z).round).player (s z).offset
  refine sampled_bound (q := q) (e := e) env.registry env.coins ca player ?_ _ ?_
  · intro z
    exact Replay.eligible_of_size _ _ (affordable env (s z).allowed (s z).size)
  intro ω _ hit
  let r := s (advice d plan ω)
  have ok := (replay r.pins r.round).correct_of_nonempty r.offset _
    (payload_prefix r.pins r.round (authorityInput d.game en.book ω)) hit.nonempty
  unfold player
  rw [ok]
  exact hit

private theorem issuer_bound (env : Conditional.Environment d plan en q) (keys : List Key) :
    d.law.probability (fun ω => ∃ k ∈ keys, IssuerKeyPresent (en.book ω) k)
      ≤ (keys.length : Rat) * keyMassLimit := by
  induction keys with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false,Law.probability_false,
      List.length_nil,show ((0 : Nat) : Rat) = 0 by rfl,Rat.zero_mul,Rat.le_refl]
  | cons k ks ih =>
    have bound := Rat.le_trans (Rat.add_le_add_right.mpr (env.enrollment.authority k))
      (Rat.add_le_add_left.mpr ih)
    rw [List.length_cons,Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl,Rat.add_mul,
      Rat.one_mul,Rat.add_comm]
    refine Rat.le_trans ?_ bound
    apply d.law.probability_le_add
    rintro ω _ absent ⟨key,selected,present⟩
    rcases List.mem_cons.mp selected with rfl | member
    · exact present
    · exact (absent ⟨key,member,present⟩).elim

@[expose] public def Known (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (keys : Advice d → List Key) (ω : Ω) : Prop :=
  ∃ k ∈ keys (advice d plan ω), IssuerKeyPresent (en.book ω) k

public theorem known_bound (env : Conditional.Environment d plan en q)
    (keys : Advice d → List Key) (n : Nat) (len : ∀ z, (keys z).length ≤ n) :
    d.law.probability (Known d plan en keys) ≤ (n : Rat) * keyMassLimit := by
  refine d.law.selection_bound_of_joint (advice d plan) en.seed _
    (fun z ω => ∃ k ∈ keys z, IssuerKeyPresent (en.book ω) k) _ (fun _ _ h => h) ?_ ?_ ?_
  · intro z
    exact Rat.le_trans (issuer_bound env (keys z))
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (len z))
        (by unfold keyMassLimit; decide +kernel))
  · intro z seed
    rw [d.law.probability_congr (Q := fun ω => en.seed ω = seed ∧ advice d plan ω = z)
      (fun _ _ => and_comm),Rat.mul_comm]
    exact env.coins.seed_grid seed z
  · intro z u v hu hv same
    rw [(env.registry.agree hu hv same).2.1]

@[expose] public def Selected (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (m : Nat) (trials : Nat → Advice d → Trial d.limits)
    (keys : Advice d → List Key) (ω : Ω) : Prop :=
  (∃ j, j < m ∧ Hit d plan en (trials j) ω) ∨ Known d plan en keys ω

public theorem selected_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (m : Nat) (trials : Nat → Advice d → Trial d.limits)
    (keys : Advice d → List Key) (n : Nat) (len : ∀ z, (keys z).length ≤ n) :
    d.law.probability (Selected d plan en m trials keys) ≤
      (m : Rat) * e.authority + (n : Rat) * keyMassLimit := by
  have family := d.law.union_bound m (fun j => Hit d plan en (trials j)) e.authority
    (fun j _ => hit_bound env ca (trials j))
  refine Rat.le_trans ?_ (Rat.le_trans (Rat.add_le_add_right.mpr family)
    (Rat.add_le_add_left.mpr (known_bound env keys n len)))
  exact d.law.probability_le_add (fun _ _ no h => h.resolve_right no)

end TlsAuthentication.Foundations.Authority.Exact
