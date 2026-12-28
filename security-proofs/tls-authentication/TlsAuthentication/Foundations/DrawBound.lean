module

public import TlsAuthentication.Foundations.DrawSwap
import all TlsAuthentication.Foundations.GeneratorMatch
import all tls.Random
import all HostComp
import all Partial

/-!
# Adaptive first-connect bounds with no per-position loss

One fixed, independently priced query handles every attacker schedule.
A readout may depend on the enrollment and service inputs and the
resulting public nonce. Its unsuccessful branch must reject.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {e : Advantages} {ε : Rat}

attribute [local irreducible] Test Rng.setup Rng.draw query

public theorem captured_list (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε) (a : d.Attacker)
    {width : Nat} {xs : List Bytes}
    (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    (work : Match.budget 1 width xs.length ≤ q.work)
    (lens : ∀ bs ∈ xs, bs.length = 32) :
    d.law.probability (CapturedNonce d plan en a (fun _ nonce => nonce ∈ xs)) ≤
      (xs.length : Rat) / 256^32 + ε := by
  have bound := transport_bound env a (fun _ nonce => nonce ∈ xs) (k := 1)
    (by decide) (Nat.le_trans (by decide) env.cost.depth)
  exact Rat.le_trans bound (list_bound env.cost gen layout work lens)

public theorem captured_singleton (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε) (a : d.Attacker)
    {width : Nat} (layout : ∀ ω, d.law.support ω → (Probe.aux d plan en ω).length = width)
    {bs : Bytes} (len : bs.length = 32) :
    d.law.probability (CapturedNonce d plan en a (fun _ nonce => nonce = bs)) ≤
      1 / 256^32 + ε := by
  have short : 1 ≤ d.limits.rounds := Nat.le_trans (by decide) env.cost.depth
  have bound := transport_bound env a (fun _ nonce => nonce = bs) (k := 1) (by decide) short
  simp only [exists_eq_left] at bound
  exact Rat.le_trans bound (singleton_bound env.cost gen layout short bs len)

@[expose] public def detector (c : Oracle.Instruction) : Oracle.Player :=
  ⟨[Oracle.CopyMove.instruction 1 (Probe.request 1)],c⟩

@[expose] public def reads (c : Oracle.Instruction) (aux : Bits) (bs : Bytes) : Prop :=
  Oracle.guess (Oracle.eval c (aux ++ true :: octets bs))

private theorem decision (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (ω : Ω) (c : Oracle.Instruction) (replace : Bool) (tape : Bytes)
    {rng : Rng} (setup : (Rng.setup ⟨d.address,(d.publicInput ω).epoch⟩
      (d.publicInput ω).cfg).run.run (d.host ω 0) = .done rng) :
    Test d plan en ω (detector c) replace tape ↔
      Oracle.guess (Oracle.eval c (Probe.aux d plan en ω ++
        (query d ω replace {rng,ideal := tape} (Probe.request 1)).2)) := by
  simp only [Test,setup,detector,Oracle.run,List.foldl_cons,List.foldl_nil,
    Oracle.CopyMove.eval 1 (Probe.request 1) (by decide : 0 < 8) (by decide : 1 < 2^1)]
  rfl

public theorem captured_detector (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (a : d.Attacker) (c : Oracle.Instruction)
    (work : Oracle.Eligible q.generator (detector c))
    (reject : ∀ ω, d.law.support ω →
      ¬ Oracle.guess (Oracle.eval c (Probe.aux d plan en ω ++ [false])))
    (paid : ∀ ω, d.law.support ω → TwoSlices (q.limits 1) e.hash (reads c (Probe.aux d plan en ω))) :
    d.law.probability (CapturedNonce d plan en a (reads c)) ≤ e.generator + 2 * e.hash := by
  let n := q.draws - 32
  let law := trialLaw d.law n
  have long : 32 ≤ q.draws := Nat.le_trans (by decide) env.cost.draws
  have split : 32+n = q.draws := Nat.add_sub_of_le long
  have joint : Product d.law law Prod.fst tape q.generator.bytesPerPart := by
    change Product _ _ _ _ q.draws
    exact split ▸ trial_product d.law n
  let ref : Bytes := List.replicate q.draws 0
  have len : ref.length = q.draws := List.length_replicate
  have gap := (real_gap gen joint work (ref := ref) len).1
  have real := transport_bound env a (reads c) (k := 1) (by decide)
    (Nat.le_trans (by decide) env.cost.depth)
  have le := d.law.probability_le_add (P := fun ω =>
      ∃ bs, reads c (Probe.aux d plan en ω) bs ∧ FirstRequest d ω bs 1)
    (Q := fun ω => Test d plan en ω (detector c) false ref) (Bad := fun _ => False) (by
      rintro ω _ _ ⟨bs,yes,req⟩
      obtain ⟨rng,setup,replies⟩ := req.replies
      apply (decision _ _ _ _ _ _ _ setup).mpr
      have reply : (query d ω false {rng,ideal := ref} (Probe.request 1)).2 =
          true :: octets bs := replies ref (by omega) false
      rw [reply]
      exact yes)
  rw [d.law.probability_false,Rat.add_zero] at le
  rw [Rat.add_comm] at gap
  refine Rat.le_trans real (Rat.le_trans le (Rat.le_trans gap (Rat.add_le_add_left.mpr ?_)))
  apply slice_bound d.law n hash
    (fun ω suffix nonce => Test d plan en ω (detector c) true (nonce ++ suffix))
  intro ω hw suffix _
  obtain ⟨A,B,ap,bp,cover⟩ := paid ω hw
  refine ⟨A,B,ap,bp,?_⟩
  intro nonce hn hit
  cases setup : (Rng.setup ⟨d.address,(d.publicInput ω).epoch⟩
      (d.publicInput ω).cfg).run.run (d.host ω 0) with
  | loops => simp only [Test,setup] at hit
  | done rng =>
    have read := (decision _ _ _ _ _ _ _ setup).mp hit
    rcases Match.ideal_reply d ω rng (nonce ++ suffix) 1 with fail | ok
    · rw [fail] at read
      exact (reject ω hw read).elim
    · rw [ok,List.take_left' hn] at read
      exact cover nonce hn read

end TlsAuthentication.Foundations.Generator
