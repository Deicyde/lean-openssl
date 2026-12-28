module

public import TlsAuthentication.Foundations.SignExactSelector
public import TlsAuthentication.Foundations.TranscriptExcess
import all TlsAuthentication.Foundations.TranscriptBound

/-!
# Distributional comparison with the signing game

Fix a network program. A signing player may depend on independent
ephemeral and host coins. Order changes may also use the enrollment
seed but preserve the signing-block law. There is no requirement
that a player recognize the successful TLS executions.
-/

namespace TlsAuthentication.Foundations.Signatures.Credit
open Targets Composition Experiment Circuit Spec.TlsConn
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat} {a : d.Attacker}

/-- The choice of circuit only sees the independent advice. The coupling
is used in the proof and does not expose the seed to the player. -/
public structure Strategy (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) where
  player : Advice d → Oracle.Player
  eligible : ∀ z, Oracle.Eligible (q.limits d.limits.rounds) (player z)
  order : Advice d → Bytes → Reindex plan.slots en.signWidth

@[expose] public def Earned (s : Strategy d plan en q) (ω : Ω) : Prop :=
  let z := advice d plan ω
  WithTape d plan (s.player z) ω ((s.order z (en.seed ω)).apply (signingTapes d plan ω))

public theorem earned_le (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (s : Strategy d plan en q) : d.law.probability (Earned s) ≤ ε := by
  let Q := fun (z : Advice d) seed xs =>
    ∃ u, d.law.support u ∧ en.seed u = seed ∧ WithTape d plan (s.player z) u xs
  have same (z : Advice d) (u : Ω) (hu : d.law.support u) (xs : List Bytes) :
      Q z (en.seed u) xs ↔ WithTape d plan (s.player z) u xs := by
    exact ⟨fun ⟨w,hw,seed,ok⟩ => (with_tape_eq env.registry _ xs hw hu seed).mp ok,
      fun ok => ⟨u,hu,rfl,ok⟩⟩
  have eq : d.law.probability (Earned s) = d.law.probability
      (fun u => Wins d plan (s.player (advice d plan u)) u) := by
    refine Eq.trans ?_ ((reorder env.coins s.order Q).trans ?_)
    · exact d.law.probability_congr fun u hu => (same _ u hu _).symm
    · exact d.law.probability_congr fun u hu => (same _ u hu _).trans (original_tape _ u)
  rw [eq]
  exact d.law.selection_bound_of_joint (advice d plan)
    (fun u => (en.seed u,signingTapes d plan u)) _
    (fun z => Wins d plan (s.player z)) ε (fun _ _ h => h)
    (fun z => game _ (s.eligible z)) env.coins.sign_grid
    (fun _ _ _ hu hv seed => wins_fixed env.registry _ hu hv seed)

/-- Real charge for a branch of CertificateVerify. The flag distinguishes
an ordinary bound transcript from an omitted final ServerHello. -/
@[expose] public def FreshMessage (d : Deployment Ω S) (a : d.Attacker) (flag : Bool) :=
  d.game.AtFlight (instrument actual) a (fun p h _ b w =>
    b.sentinel = flag ∧ p.Allows p.cfg.host w.key ∧ ¬ Prior h w)

@[expose] public def Need (d : Deployment Ω S) (q : Resources) (a : d.Attacker)
    (flag : Bool) (ω : Ω) : Prop :=
  ¬ Meter.Overrun d q.draws a ω ∧ FreshMessage d a flag ω

public theorem need_sub {ω : Ω} {flag : Bool} (h : Need d q a flag ω) :
    Required d (instrument actual) q a ω := by
  obtain ⟨meter,v,run,yes,fresh,last,t,b,w,cap,_,grant,new⟩ := h
  exact ⟨meter,v,run,yes,fresh,last,t,b,w,cap,grant,new⟩

/-- A missed sample may be paid out of wins on other samples. We only
require a comparison of total masses, with no per-cell success premise. -/
@[expose] public def Balanced (law : Law Ω) (P Q : Ω → Prop) : Prop :=
  law.mass (fun u => P u ∧ ¬ Q u) ≤ law.mass (fun u => Q u ∧ ¬ P u)

public theorem compare (law : Law Ω) (P Q : Ω → Prop) (balance : Balanced law P Q) :
    law.probability P ≤ law.probability Q := by
  have diff : law.probability (fun u => P u ∧ ¬ Q u) ≤ law.probability (fun u => Q u ∧ ¬ P u) := by
    unfold Law.probability
    rw [Rat.div_def,Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr balance)
      (Rat.le_of_lt (Rat.inv_pos.mpr law.total_pos))
  rw [law.probability_split P Q,law.probability_split Q P,
    law.probability_congr (P := fun u => Q u ∧ P u) (Q := fun u => P u ∧ Q u)
      (fun _ _ => and_comm),
    law.probability_congr (P := fun u => ¬ Q u ∧ P u) (Q := fun u => P u ∧ ¬ Q u)
      (fun _ _ => and_comm),
    law.probability_congr (P := fun u => ¬ P u ∧ Q u) (Q := fun u => Q u ∧ ¬ P u)
      (fun _ _ => and_comm)]
  exact Rat.add_le_add_left.mpr diff

public theorem charge (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (s : Strategy d plan en q) {P : Ω → Prop} (paid : Balanced d.law P (Earned s)) :
    d.law.probability P ≤ ε := Rat.le_trans (compare _ _ _ paid) (earned_le env game s)

end TlsAuthentication.Foundations.Signatures.Credit
