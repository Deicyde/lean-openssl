module

public import TlsAuthentication.Foundations.SignatureCells
public import TlsAuthentication.Foundations.SignOrderBlocks

/-!
# Coupling the service's signing slots to the signing challenger

For a fixed independent tape, allow a bijection of the fixed-width
signing blocks for each enrollment. It changes only the order in which
the proof relates the coins. The player itself receives exactly the
public input prescribed by the game. It cannot read the rearrangement,
the enrollment seed or any private block.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment Circuit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {r : Recorder} {ε : Rat}

@[expose] public def unchanged (slots width : Nat) : Reindex slots width :=
  ⟨id,fun _ h => h,fun _ _ _ _ eq => eq⟩

@[expose] public def WithTape (d : Deployment Ω S) (plan : ServicePlan S)
    (p : Oracle.Player) (ω : Ω) (xs : List Bytes) : Prop :=
  Win d.server (d.initial ω) (d.publicInput ω) (fun j => xs[j]?.getD []) plan.slots p

public theorem original_tape (p : Oracle.Player) (ω : Ω) :
    WithTape d plan p ω (signingTapes d plan ω) ↔ Wins d plan p ω := by
  have same : ∀ j, j < plan.slots →
      (signingTapes d plan ω)[j]?.getD [] = plan.signCoins (d.initial ω) j := by
    intro j hj
    simp only [signingTapes,List.getElem?_map,List.getElem?_range,hj,
      Option.map_some,Option.getD_some]
  unfold WithTape Wins Win
  rw [query_congr d.server (d.publicInput ω) (s := d.initial ω) rfl same]

public theorem with_tape_eq (reg : Registered d en) (p : Oracle.Player) (xs : List Bytes)
    {u v : Ω} (hu : d.law.support u) (hv : d.law.support v) (seed : en.seed u = en.seed v) :
    WithTape d plan p u xs ↔ WithTape d plan p v xs := by
  obtain ⟨pub,_,keys⟩ := reg.agree hu hv seed
  unfold WithTape Win
  rw [pub,query_congr d.server (d.publicInput v) (n := plan.slots)
    (coins := fun j => xs[j]?.getD []) (coins' := fun j => xs[j]?.getD []) keys (fun _ _ => rfl)]

/-- Only the indicated cell is charged to this player. No correspondence
between the two histories is required on other runs. -/
@[expose] public def Covers (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (r : Recorder) (a : d.Attacker) (z : Advice d) : Prop :=
  ∃ (order : Bytes → Reindex plan.slots en.signWidth) (p : Oracle.Player),
    Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ ω, d.law.support ω →
      Cell d plan r q a z ω →
        WithTape d plan p ω ((order (en.seed ω)).apply (signingTapes d plan ω))

public theorem covers_same {a : d.Attacker} {z : Advice d}
    (ok : ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧
      ∀ ω, d.law.support ω → Cell d plan r q a z ω → Wins d plan p ω) :
    Covers d plan en q r a z := by
  obtain ⟨p,price,good⟩ := ok
  exact ⟨fun _ => unchanged _ _,p,price,fun ω hw hit => (original_tape p ω).mpr (good ω hw hit)⟩

@[expose] public def Residual (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) (ε : Rat) : Prop :=
  0 < ε → ε < 1 → ∀ a z,
    q.work < tableWork q (rows d plan r q a z).length →
    ε < ((rows d plan r q a z).length : Rat) * keyMassLimit →
    Covers d plan en q r a z

public theorem residual_of_sampled (sim : SampledSimulation d plan q r) :
    Residual d plan en q r ε := by
  intro _ _ a z _ _
  exact covers_same (ordinary_cell sim a z)

/-- This intermediate result is proved for every fixed tape. The
predicate Q is on enrollment and ordered blocks alone. Both branches
supply its primitive bound independently of the actual advice. -/
public theorem fixed_cell (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (rest : Residual d plan en q r ε) (pos : 0 < ε) (small : ε < 1)
    (a : d.Attacker) (z : Advice d) :
    ∃ (order : Bytes → Reindex plan.slots en.signWidth) (Q : Bytes → List Bytes → Prop),
      (∀ ω, d.law.support ω → Cell d plan r q a z ω →
        Q (en.seed ω) ((order (en.seed ω)).apply (signingTapes d plan ω))) ∧
      d.law.probability (fun ω => Q (en.seed ω) (signingTapes d plan ω)) ≤ ε := by
  let keys := rows d plan r q a z
  by_cases few : (keys.length : Rat) * keyMassLimit ≤ ε
  · let Q := fun (seed : Bytes) (_ : List Bytes) => ∃ v, d.law.support v ∧ en.seed v = seed ∧
      initialBits (d.publicInput v) ∈ keys
    refine ⟨fun _ => unchanged _ _,Q,fun ω hw hit => ⟨ω,hw,rfl,cell_mem hw hit⟩,?_⟩
    refine Rat.le_trans ?_ (Rat.le_trans (inputs_mass env.registry env.enrollment keys) few)
    have sub := d.law.probability_le_add
      (P := fun ω => Q (en.seed ω) (signingTapes d plan ω))
      (Q := fun ω => initialBits (d.publicInput ω) ∈ keys)
      (Bad := fun _ => False) (by
        rintro ω hw _ ⟨v,hv,eq,mem⟩
        rw [← (env.registry.agree hv hw eq).1]
        exact mem)
    rw [d.law.probability_false,Rat.add_zero] at sub
    exact sub
  have pay : Covers d plan en q r a z := by
    by_cases fits : tableWork q keys.length ≤ q.work
    · exact covers_same (sparse_cell env r a z fits)
    exact rest pos small a z (Nat.lt_of_not_ge fits) (Rat.not_le.mp few)
  obtain ⟨order,p,eligible,works⟩ := pay
  let Q := fun seed xs => ∃ v, d.law.support v ∧ en.seed v = seed ∧ WithTape d plan p v xs
  refine ⟨order,Q,fun ω hw hit => ⟨ω,hw,rfl,works ω hw hit⟩,?_⟩
  refine Rat.le_trans ?_ (game p eligible)
  have sub := d.law.probability_le_add
    (P := fun ω => Q (en.seed ω) (signingTapes d plan ω)) (Q := Wins d plan p)
    (Bad := fun _ => False) (by
      rintro ω hw _ ⟨v,hv,eq,hit⟩
      exact (original_tape p ω).mp ((with_tape_eq env.registry p _ hv hw eq).mp hit))
  rw [d.law.probability_false,Rat.add_zero] at sub
  exact sub

end TlsAuthentication.Foundations.Signatures
