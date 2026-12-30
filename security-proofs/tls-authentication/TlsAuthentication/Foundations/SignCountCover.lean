module

public import TlsAuthentication.Foundations.SignCountReindex
public import TlsAuthentication.Foundations.ServiceMassCount
import all TlsAuthentication.Foundations.SignOrderMass

/-!
# Counting required and successful signing tapes at each enrollment

Use positive atoms of the given law for both counts. Repeated atoms,
different host grids, and different ephemeral tapes for one seed and
one signing tape do not contribute extra copies. Every valid signing
tape at a supported seed occurs, by the original joint distribution.
-/

namespace TlsAuthentication.Foundations.Signatures.TapeCount
open Targets Composition

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {r : Recorder} {a : d.Attacker} {z : Advice d}
  {p : Oracle.Player} {seed : Bytes} {t : List Bytes} {P : Ω → Prop}

/-- Distinct signing tapes realized by supported samples with the given
seed and property. No normalization by the seed mass is needed. -/
public noncomputable def tapes (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (seed : Bytes) (P : Ω → Prop) : List (List Bytes) :=
  ServiceMass.hits d.law (signingTapes d plan) (fun u => en.seed u = seed ∧ P u)

public theorem mem_tapes :
    t ∈ tapes d plan en seed P ↔
      ∃ u, d.law.support u ∧ signingTapes d plan u = t ∧ en.seed u = seed ∧ P u :=
  ServiceMass.mem_hits _ _ _ _

public theorem valid (coins : IndependentCoins d plan en)
    (mem : t ∈ tapes d plan en seed P) : Blocks plan.slots en.signWidth t := by
  obtain ⟨u,hu,rfl,_⟩ := mem_tapes.mp mem
  exact signing_blocks coins u hu

/-- A reindexed valid tape has an actual representative. This also
covers a signing tape whose blocks all have width zero. -/
public theorem present (coins : IndependentCoins d plan en)
    {u : Ω} (hu : d.law.support u) (shape : Blocks plan.slots en.signWidth t) :
    ∃ v, d.law.support v ∧ signingTapes d plan v = t ∧ en.seed v = en.seed u ∧
      advice d plan v = advice d plan u := by
  apply Classical.byContradiction
  intro no
  have scaled := atom_scaled coins hu shape
  have absent := d.law.probability_of_disjoint_support
    (fun v => signingCell d plan en v = (advice d plan u,en.seed u,t)) (by
      intro v hv eq
      simp only [signingCell,Prod.mk.injEq] at eq
      exact no ⟨v,hv,eq.2.2,eq.2.1,eq.1⟩)
  rw [absent,Rat.zero_mul,Rat.zero_mul] at scaled
  exact (by decide : (0 : Rat) ≠ 1) scaled

/-- In particular the successful tapes are precisely the valid tapes
on which the fixed player wins, holding the seed fixed. -/
public theorem winning_tapes (reg : Registered d en) (coins : IndependentCoins d plan en)
    (p : Oracle.Player) {u : Ω} (hu : d.law.support u) :
    t ∈ tapes d plan en (en.seed u) (Wins d plan p) ↔
      Blocks plan.slots en.signWidth t ∧ WithTape d plan p u t := by
  constructor
  · intro h
    refine ⟨valid coins h,?_⟩
    obtain ⟨v,hv,rfl,same,win⟩ := mem_tapes.mp h
    exact (with_tape_eq reg p _ hv hu same).mp ((original_tape p v).mpr win)
  rintro ⟨ok,win⟩
  obtain ⟨v,hv,rfl,same,_⟩ := present coins hu ok
  exact mem_tapes.mpr ⟨v,hv,rfl,same,(original_tape p v).mp
    ((with_tape_eq reg p _ hv hu same).mpr win)⟩

/-- Keep the same player for every seed. The only quantity compared
is the number of distinct tapes on each side of a single seed. -/
public theorem player_iff (reg : Registered d en) (coins : IndependentCoins d plan en)
    (p : Oracle.Player) (P : Ω → Prop) :
    (∃ order : Bytes → Reindex plan.slots en.signWidth, ∀ u, d.law.support u → P u →
      WithTape d plan p u ((order (en.seed u)).apply (signingTapes d plan u))) ↔
    ∀ seed, (tapes d plan en seed P).length ≤ (tapes d plan en seed (Wins d plan p)).length := by
  have step (s : Bytes) :=
    reindex_iff (xs := tapes d plan en s P) (ys := tapes d plan en s (Wins d plan p))
      (ServiceMass.nodup _ _ _) (ServiceMass.nodup _ _ _)
      (fun _ h => valid coins h) (fun _ h => valid coins h)
  constructor
  · rintro ⟨order,all⟩ s
    refine (step s).mp ⟨order s,?_⟩
    intro xs hx
    obtain ⟨u,hu,rfl,rfl,needed⟩ := mem_tapes.mp hx
    exact (winning_tapes reg coins p hu).mpr
      ⟨(order _).keeps _ (signing_blocks coins u hu),all u hu needed⟩
  intro counts
  have each := fun s => (step s).mpr (counts s)
  refine ⟨fun s => (each s).choose,?_⟩
  intro u hu needed
  have mem : signingTapes d plan u ∈ tapes d plan en (en.seed u) P :=
    mem_tapes.mpr ⟨u,hu,rfl,rfl,needed⟩
  exact ((winning_tapes reg coins p hu).mp ((each _).choose_spec _ mem)).2

/-- Exact characterization of the original fixed-advice construction.
No success on a particular ordering or agreement of histories is required. -/
public theorem covers_iff (reg : Registered d en) (coins : IndependentCoins d plan en) :
    Covers d plan en q r a z ↔
      ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧ ∀ seed,
        (tapes d plan en seed (Cell d plan r q a z)).length ≤
          (tapes d plan en seed (Wins d plan p)).length := by
  constructor
  · rintro ⟨order,p,ok,all⟩
    exact ⟨p,ok,(player_iff reg coins p _).mp ⟨order,all⟩⟩
  rintro ⟨p,ok,counts⟩
  obtain ⟨order,all⟩ := (player_iff reg coins p _).mpr counts
  exact ⟨order,p,ok,all⟩

end TlsAuthentication.Foundations.Signatures.TapeCount
