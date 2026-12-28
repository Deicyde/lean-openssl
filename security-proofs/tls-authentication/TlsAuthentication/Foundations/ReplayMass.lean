module

public import TlsAuthentication.Foundations.ReplayEdge
import all TlsAuthentication.Assembly

/-!
# Counting rows after fixing independent advice

Randomized enrollment bounds the mass covered by each input row, even
when the row list depends on the full grid and the service tape. This
gives a second way to charge sparse events. It also tests the actual
delivery relation, which omits overruns and unsuccessful samples.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

/-- Each supported encoding identifies a public directory. Choose one
active key from it, then apply the enrollment dictionary theorem. -/
public theorem inputs_mass (reg : Registered d en) (rand : RandomizedEnrollment d en)
    (xs : List Circuit.Bits) :
    d.law.probability (fun ω => authorityInput d.game en.book ω ∈ xs) ≤
      (xs.length : Rat) * keyMassLimit := by
  let atKey := fun bits k => ∃ ω, d.law.support ω ∧ authorityInput d.game en.book ω = bits ∧
    ServiceKeyPresent (d.publicInput ω) k
  have existsKey (ω : Ω) (hw : d.law.support ω) : ∃ k, ServiceKeyPresent (d.publicInput ω) k := by
    obtain ⟨k, grant, mem, _, key, _⟩ := rand.target ω hw
    exact ⟨k,grant,mem,key⟩
  obtain ⟨ω₀,hw₀⟩ := d.law.exists_support
  let key := fun bits => if yes : ∃ k, atKey bits k then Classical.choose yes
    else Classical.choose (existsKey ω₀ hw₀)
  have bound := rand.dictionary_bound (xs.map key)
  rw [List.length_map] at bound
  refine Rat.le_trans ?_ bound
  have cover (ω : Ω) (hw : d.law.support ω) (_ : ¬ False)
      (mem : authorityInput d.game en.book ω ∈ xs) :
      ∃ k ∈ xs.map key, ServiceKeyPresent (d.publicInput ω) k := by
    let bits := authorityInput d.game en.book ω
    obtain ⟨k,hk⟩ := existsKey ω hw
    have yes : ∃ k, atKey bits k := ⟨k,ω,hw,rfl,hk⟩
    have selected : atKey bits (key bits) := by
      rw [show key bits = Classical.choose yes by simp only [key, dite_eq_left yes]]
      exact Classical.choose_spec yes
    obtain ⟨v,hv,eq,member⟩ := selected
    have pub := (reg.replay_input hv hw (fun i => congrArg (fun bs => Circuit.wire bs i) eq)).1
    exact ⟨_,List.mem_map.mpr ⟨bits,mem,rfl⟩,pub ▸ member⟩
  simpa only [d.law.probability_false, Rat.add_zero] using
    d.law.probability_le_add (Bad := fun _ => False) cover

public theorem rows_mass (env : Conditional.Environment d plan en q)
    (R : Advice d → Ω → Bytes → Prop) (n : Nat)
    (rows : ∀ z, ReplayTable.rowCount d.law (authorityInput d.game en.book) (R z) ≤ n) :
    d.law.probability (fun ω => ∃ x, R (advice d plan ω) ω x) ≤ (n : Rat) * keyMassLimit := by
  let keys := fun z => ReplayTable.rowKeys d.law (authorityInput d.game en.book) (R z)
  refine d.law.selection_bound_of_joint (advice d plan) en.seed _
    (fun z ω => authorityInput d.game en.book ω ∈ keys z) _ ?_ ?_ ?_ ?_
  · intro ω hw hit
    exact (ReplayTable.mem_rowKeys _ _ _ _).mpr ⟨ω,hw,rfl,hit⟩
  · intro z
    exact Rat.le_trans (inputs_mass env.registry env.enrollment (keys z))
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (rows z))
        (by unfold keyMassLimit; decide +kernel))
  · intro z a
    rw [d.law.probability_congr (Q := fun ω => en.seed ω = a ∧ advice d plan ω = z)
      (fun _ _ => and_comm), Rat.mul_comm]
    exact env.coins.seed_grid a z
  · intro z u v hu hv eq
    rw [env.registry.authorityInput_eq hu hv eq]

/-- The table count is a sufficient condition even without a primitive
game whenever the enrollment mass bound alone pays for all the rows. -/
public theorem authorization_of_row_mass (env : Conditional.Environment d plan en q)
    (limit : ∀ a i, i < 16384 → ∃ n : Nat, (n : Rat) * keyMassLimit ≤ e.authority ∧
      ∀ z, ReplayTable.rowCount d.law (authorityInput d.game en.book)
        (EdgeRow d plan en q a z i) ≤ n)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  refine authorization_of_edges env ?_ v r hr
  intro a i hi
  obtain ⟨n,paid,rows⟩ := limit a i hi
  exact Rat.le_trans (rows_mass env (fun z => EdgeRow d plan en q a z i) n rows) paid

private theorem meter_le (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (v : VerifiedImplementation d.address) (errors : e.Nonnegative) :
    worst d (Meter.Overrun d q.draws) ≤ (budget d v plan q e).total := by
  obtain ⟨ht,_,hs,he,hc⟩ := Conditional.components errors d v plan q
  have ca : 0 ≤ e.issuance := Rat.mul_nonneg (by decide) errors.2.1
  have left {x y : Rat} (p : 0 ≤ x) : y ≤ x + y := by
    simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := y)).mpr p
  have right {x y : Rat} (p : 0 ≤ y) : x ≤ x + y := by
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := x)).mpr p
  exact Rat.le_trans (left ca) (Rat.le_trans (left ht)
    (Rat.le_trans (right hs) (Rat.le_trans (right he) (right hc))))

/-- The delivery threshold and measured overrun bound force some fixed
advice to need more than 2^127 rows in the exact input-indexed table.
This makes no claim about the smallest equivalent circuit. -/
public theorem delivery_rows {v : VerifiedImplementation d.address} {relay : d.Attacker}
    (env : Conditional.Environment d plan en q) (errors : e.Nonnegative)
    (small : (budget d v plan q e).total ≤ maxRisk)
    (live : Interoperates d relay minDelivery) :
    ∃ z, 2^127 < ReplayTable.rowCount d.law (authorityInput d.game en.book)
      (Delivered d plan q relay z) := by
  apply Classical.byContradiction
  intro no
  have bound := rows_mass env (Delivered d plan q relay) (2^127)
    (fun z => Nat.le_of_not_lt (fun lt => no ⟨z,lt⟩))
  have over := Rat.le_trans (Conditional.le_worst d (Meter.Overrun d q.draws) relay)
    (Rat.le_trans (meter_le d plan q v errors) small)
  have cap := (Recorder.actual_recording d env.clock env.framing).all
  have fail : d.law.probability (Raw d relay) ≤ minDelivery := by
    refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.le_trans
      (Rat.le_trans (Rat.add_le_add_right.mpr bound) (Rat.add_le_add_left.mpr over)) ?_)
    · rintro ω hw within ⟨view,done,ok,_⟩
      obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample relay ω).schedule) (past := [])
        (execute_iff.mp done).1).mpr ok
      obtain ⟨last,t,b,w,hit⟩ := cap relay ω view sent hw done world
      exact ⟨_,rfl,within,view,done,ok,last,t,b,w,hit,rfl⟩
    · unfold keyMassLimit maxRisk minDelivery
      decide +kernel
  exact Rat.not_lt.mpr fail live.2

end TlsAuthentication.Foundations.Authority
