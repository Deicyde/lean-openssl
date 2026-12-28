module

public import TlsAuthentication.Foundations.DigestJoint
import all TlsAuthentication.Foundations.SessionUnion

/-!
# Replay on independent cells and charge only the remaining errors

The cell index may use the entire deployment sample and the rest of the
ideal tape. It cannot depend on the fresh 32-byte challenge. The selector
may ignore expensive rows. Only a selected nonce needs a replay.
-/

namespace TlsAuthentication.Foundations.Origins.DigestJoint
open Targets Composition Circuit Experiment Generator TranscriptReplay Spec.TlsConn
open Dictionary (nonce Hit Occurs)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {u : Ω} {P : Ω → Prop} {e : Advantages}
  {ε : Rat}

public abbrev Selection (Ω : Type) := Ω × Bytes → Ω → Prop

@[expose] public def cell (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (s : Selection Ω) (z : Ω × Bytes) (u : Ω) :=
  Event d plan q a u ∧ s z u

@[expose] public def Paid (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (s : Selection Ω) (x : Trial Ω) :=
  let P := cell d plan q a s (x.1,x.2.2)
  costAt d plan q a P ≤ q.work ∧
    ∃ u, d.law.support u ∧ P u ∧ nonce d a u = x.2.1

public theorem paid_bound (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε) (a : d.Attacker) (s : Selection Ω) :
    (joint d q).probability (Paid d plan q a s) ≤ ε := by
  apply nonce_bound d.law (q.draws - 32) hash
  intro z
  by_cases small : costAt d plan q a (cell d plan q a s z) ≤ q.work
  · obtain ⟨p,price,win⟩ := compile_cell (a := a) (P := cell d plan q a s z) env
      (fun _ _ h => h.1)
    refine ⟨p,⟨price.1,Nat.le_trans price.2 small⟩,?_⟩
    rintro x hx rfl ⟨_,u,hu,take,eq⟩
    rw [← eq]
    exact win u hu take
  · let idle : Oracle.Player := ⟨[],⟨TranscriptReplay.empty,TranscriptReplay.empty⟩⟩
    have low := env.cost.size.network
    have large := env.cost.traffic
    have cost := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
      (Nat.succ_le_succ env.cost.depth)) env.cost.simulation
    have ok : Oracle.Eligible (q.limits 1) idle := by
      refine ⟨Nat.zero_le _,?_⟩
      change 0 + (TranscriptReplay.empty.size + TranscriptReplay.empty.size) ≤ q.work
      have empty : TranscriptReplay.empty.size = 26 := by decide +kernel
      omega
    refine ⟨idle,ok,?_⟩
    rintro x hx rfl hit
    exact (small hit.1).elim

/-- Charge one hash player. Either type of signed evidence can be used
for any nonce. No agreement between the two source runs is required. -/
@[expose] public noncomputable def loss (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (P : Ω → Prop)
    (c : Oracle.Instruction) (s : Selection Ω) :=
  d.law.probability (fun u => P u ∧ ¬ reads c (Probe.aux d plan en u) (nonce d a u)) +
  (joint d q).probability (fun x => reads c (Probe.aux d plan en x.1) x.2.1 ∧
    ¬ Paid d plan q a s x)

public theorem before (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (sub : ∀ u, d.law.support u → P u → Event d plan q a u)
    (c : Oracle.Instruction) (fit : Oracle.Eligible q.generator (detector c)) :
    d.law.probability P ≤
      ((joint d q).probability (fun x => reads c (Probe.aux d plan en x.1) x.2.1) + ε) +
      d.law.probability (fun u => P u ∧ ¬ reads c (Probe.aux d plan en u) (nonce d a u)) := by
  refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.add_le_add_right.mpr
    (Cancellation.captured env gen a c fit))
  intro u hu no hit
  obtain ⟨⟨v,last,t,b,w,done,cap,eq⟩,_⟩ := occurrence env hu (sub u hu hit)
  refine ⟨v,last,t,b,w,done,cap,?_⟩
  rw [eq]
  exact Classical.byContradiction fun miss => no ⟨hit,miss⟩

public theorem one (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (sub : ∀ u, d.law.support u → P u → Event d plan q a u)
    (c : Oracle.Instruction) (fit : Oracle.Eligible q.generator (detector c))
    (s : Selection Ω) :
    d.law.probability P ≤ e.generator + e.hash + loss d plan en q a P c s := by
  have after := (joint d q).probability_le_add
    (P := fun x => reads c (Probe.aux d plan en x.1) x.2.1)
    (Q := Paid d plan q a s)
    (Bad := fun x => reads c (Probe.aux d plan en x.1) x.2.1 ∧ ¬ Paid d plan q a s x)
    (fun _ _ no yes => Classical.byContradiction fun miss => no ⟨yes,miss⟩)
  have upper := Rat.le_trans after (Rat.add_le_add_right.mpr (paid_bound env hash a s))
  refine Rat.le_trans (before env gen sub c fit)
    (Rat.le_trans (Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr upper)) ?_)
  apply (fun {x y : Rat} (eq : x = y) => show x ≤ y from eq ▸ Rat.le_refl)
  unfold loss
  ac_rfl

public theorem uncovered (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (sub : ∀ u, d.law.support u → P u → Event d plan q a u)
    (high : e.generator + 2 * e.hash < d.law.probability P)
    (c : Oracle.Instruction) (fit : Oracle.Eligible q.generator (detector c))
    (s : Selection Ω) :
    e.hash < loss d plan en q a P c s := by
  rw [show (2:Rat) = 1+1 by decide +kernel,Rat.add_mul,Rat.one_mul,← Rat.add_assoc] at high
  exact Rat.not_le.mp fun low => Rat.not_le.mpr high (Rat.le_trans
    (one (e := e) env gen hash sub c fit s) (Rat.add_le_add_left.mpr low))

end TlsAuthentication.Foundations.Origins.DigestJoint
