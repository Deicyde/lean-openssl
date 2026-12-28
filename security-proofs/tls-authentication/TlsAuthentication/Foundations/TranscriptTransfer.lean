module

public import TlsAuthentication.Foundations.TranscriptObserved
import all TlsAuthentication.Foundations.DrawBound
import all TlsAuthentication.Foundations.GeneratorMatch
import all TlsAuthentication.Foundations.SessionUnion
import all tls.Random
import all HostComp
import all Partial

/-!
# Two unconditional probability comparisons at the synthesized prices

Use the exact joint law appearing in the generator assumption. The real
comparison moves the first connect call to host row one. The ideal
comparison uses the very same generator player and one transcript
player fixed before drawing the sample.
-/

namespace TlsAuthentication.Foundations.Origins.TranscriptReplay
open Targets Composition Experiment Circuit Spec.TlsConn Generator
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {e : Advantages}

attribute [local irreducible] Test Rng.setup Rng.draw query

@[expose] public def joint (d : Deployment Ω S) (q : Resources) := trialLaw d.law (q.draws - 32)

public theorem product (env : Conditional.Environment d plan en q) :
    Product d.law (joint d q) Prod.fst tape q.generator.bytesPerPart := by
  have long : 32 ≤ q.draws := Nat.le_trans (by decide) env.cost.draws
  have h := trial_product d.law (q.draws - 32)
  rw [Nat.add_sub_of_le long] at h
  exact h

@[expose] public def outcome (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (tester : Oracle.Player) (ideal : Bool) (x : Trial Ω) :=
  Test d plan en x.1 tester ideal (tape x)

public theorem real (env : Conditional.Environment d plan en q)
    (c : Oracle.Instruction) (cover : CoversFlight d plan en q (instrument actual) a
      SignedOmission (reads c)) :
    d.law.probability (Dictionary.Hit d q a SignedOmission) ≤
      (joint d q).probability (outcome d plan en (detector c) false) := by
  have cap := capture_le env (Recorder.actual_recording d env.clock env.framing) cover
  have first := transport_bound env a (reads c) (k := 1) (by decide)
    (Nat.le_trans (by decide) env.cost.depth)
  have le := Rat.le_trans cap first
  refine Rat.le_trans le ?_
  rw [← (product env).2.1]
  apply Origins.event_le
  rintro x hx ⟨bs,yes,req⟩
  obtain ⟨rng,setup,replies⟩ := req.replies
  apply (Generator.decision _ _ _ _ _ _ _ setup).mpr
  have len : (tape x).length = q.draws := (product env).1.1 x hx
  have space := env.cost.draws
  have reply : (query d x.1 false {rng,ideal := tape x} (Probe.request 1)).2 =
      true :: octets bs := replies (tape x) (by omega) false
  rw [reply]
  exact yes

public theorem ideal (c : Oracle.Instruction) (p : Oracle.Player)
    (reject : ∀ u, d.law.support u →
      ¬ Oracle.guess (Oracle.eval c (Probe.aux d plan en u ++ [false])))
    (verify : ∀ u, d.law.support u → ∀ bs : Bytes, bs.length = 32 →
      reads c (Probe.aux d plan en u) bs → TranscriptHash.Win bs p) :
    (joint d q).probability (outcome d plan en (detector c) true) ≤
      (joint d q).probability (fun x => TranscriptHash.Win x.2.1 p) := by
  apply Origins.event_le
  rintro ⟨u,bs,rest⟩ hx hit
  obtain ⟨hu,len,_⟩ := (trial_support _ _ _).mp hx
  change Test d plan en u (detector c) true (bs ++ rest) at hit
  cases setup : (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩
      (d.publicInput u).cfg).run.run (d.host u 0) with
  | loops => simp only [Test,setup] at hit
  | done rng =>
    have read := (Generator.decision _ _ _ _ _ _ _ setup).mp hit
    rcases Match.ideal_reply d u rng (bs ++ rest) 1 with fail | ok
    · rw [fail] at read
      exact (reject u hu read).elim
    · rw [ok,List.take_left' len] at read
      exact verify u hu bs len read

/-- The two player sizes are explicit. Neither a game bound nor any
resource comparison is needed for the probability inequalities. -/
public theorem comparisons (env : Conditional.Environment d plan en q) (a : d.Attacker) :
    ∃ tester p,
      Oracle.Eligible ⟨generatorWork d plan en q a,q.draws,q.draws⟩ tester ∧
      Oracle.Eligible ⟨hashWork d q a,1,0⟩ p ∧
      d.law.probability (Dictionary.Hit d q a SignedOmission) ≤
        (joint d q).probability (outcome d plan en tester false) ∧
      (joint d q).probability (outcome d plan en tester true) ≤
        (joint d q).probability (fun x => TranscriptHash.Win x.2.1 p) := by
  obtain ⟨c,p,size,cost,cover,reject,win⟩ := both env a
  exact ⟨detector c,p,size,cost,real env c cover,ideal c p reject win⟩

public theorem one_hash (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (first : generatorWork d plan en q a ≤ q.work) (second : hashWork d q a ≤ q.work) :
    d.law.probability (Dictionary.Hit d q a SignedOmission) ≤ e.generator + e.hash := by
  obtain ⟨tester,p,fit,paid,before,after⟩ := comparisons env a
  have gap := (gen _ _ _ (product env) tester ⟨fit.1,Nat.le_trans fit.2 first⟩).1
  have upper := hash _ _ _ (nonce_uniform d.law (q.draws - 32)) p
    ⟨paid.1,Nat.le_trans paid.2 second⟩
  rw [Rat.add_comm] at gap
  exact Rat.le_trans before (Rat.le_trans gap (Rat.add_le_add_left.mpr (Rat.le_trans after upper)))

end TlsAuthentication.Foundations.Origins.TranscriptReplay
